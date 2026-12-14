"""Batch compile read-file tests and feed the observations to the upstream runner."""
import math
import re
import subprocess
import sys
import tempfile
from pathlib import Path

import purepy_conformance as suite
from purepy.check_program import MAIN, check_module, check_program, exit_code, module_path


def decode(data):
    chars = iter(data)

    def integer(first=""):
        return int(first + "".join(iter(lambda: next(chars), ";")))

    def text():
        return bytes(integer(c) for c in iter(lambda: next(chars), ".")).decode()

    def read(c):
        if c == "i":
            return integer()
        if c == "f":
            return math.ldexp(integer(), integer())
        if c == "s":
            return text()
        if c in "[(":
            parts = [read(x) for x in iter(lambda: next(chars), ".")]
            return parts if c == "[" else tuple(parts)
        if c in "{o":
            cls = text().split(".")[-1] if c == "o" else None
            pairs = {}
            while (x := next(chars)) != ".":
                key = bytes([integer(x)]) + text().encode()
                pairs[key.decode()] = read(next(chars))
            if cls:
                return cls + "(" + ", ".join(f"{k}={v!r}" for k, v in pairs.items()) + ")"
            return pairs
        return {"T": True, "F": False, "N": None, "p": math.inf, "m": -math.inf,
                "n": math.nan, "+": 0.0, "-": -0.0}[c]

    stdout = "".join(str(read(c)) + "\n" for c in iter(lambda: next(chars), ":"))
    first = next(chars)
    status = "AssertionError: " + text() if first == "a" else first + "".join(chars)
    if status.startswith("e"):
        return subprocess.CompletedProcess([], int(status[1:-1]), stdout, "")
    return subprocess.CompletedProcess([], 1, stdout, status)


def quote(s):
    return '"' + s.replace('"', '""') + '"'


def modules(test):
    yield 'Simple "__main__"', suite.main_module(test)
    if test.is_dir():
        paths = {}
        for path in sorted(test.rglob("*.py")):
            parts = path.relative_to(test).with_suffix("").parts
            if parts[-1] == "__init__":
                parts = parts[:-1]
            name = None
            for part in parts:
                name = f"Simple {quote(part)}" if name is None else f"Qualified ({name}) {quote(part)}"
                paths.setdefault(name, None)
            if name:
                paths[name] = path
        yield from paths.items()


def generate(tests):
    yield "From PurePyTest Require Import Observe."
    yield "Open Scope string_scope. Set Printing Width 100000."
    for i, test in enumerate(tests):
        files = []
        for j, (name, path) in enumerate(modules(test)):
            if path:
                yield f"ReadFileString {quote(str(path))} As file{i}_{j}."
                files.append(f"({name},file{i}_{j})")
            else:
                files.append(f'({name},""%pstring)')
        main = suite.main_module(test)
        args = main.with_suffix(".args")
        argv = [main.name, *(args.read_text().splitlines() if args.exists() else [])]
        yield (f'Eval vm_compute in observe (import_modules [{";".join(files)}]) '
               f'[{";".join(map(quote,argv))}].')


def run(tests):
    with tempfile.TemporaryDirectory() as tmp:
        source = Path(tmp, "Suite.v")
        source.write_text("\n".join(generate(tests)))
        flags = ["-Q", "theories", "PurePy", "-Q", "test", "PurePyTest"]
        subprocess.run(["rocq", "compile", *flags, "test/Observe.v"], check=True)
        proc = subprocess.run(["rocq", "compile", *flags, str(source)], text=True,
                              stdout=subprocess.PIPE, check=True)
        return re.findall(r'=\s*"([^"]*)"\s*:\s*(?:String\.)?string', proc.stdout)


def check_frontend(root):
    """The rejection oracle is the upstream Isabelle-generated checker."""
    failed = total = 0
    for test in suite.tests(root):
        main = suite.main_module(test)
        diagnostic = check_program(main) if test.is_dir() else check_module(main)
        category = suite.PurePyOutcome(test.relative_to(root).parts[1])
        code, expect_error = suite.TYPE_CHECKER_VERDICT[category]
        total += 1
        if exit_code(diagnostic) != code:
            print(test.relative_to(root), "unexpected classification", diagnostic)
            failed += 1
        elif expect_error:
            expected = suite.expected_error(main.with_suffix(".error.expected").read_text().strip(), category)
            filename = (main if diagnostic.module in (MAIN, None)
                        else module_path(diagnostic.module, main.parent))
            line, col = diagnostic.position or (None, None)
            actual = f"{filename.name}:{line}:{col}: {diagnostic.message}"
            if expected not in actual:
                print(test.relative_to(root), "unexpected diagnostic", actual)
                failed += 1
    print(f"Isabelle frontend: {total-failed}/{total}")
    return failed


def main():
    root = Path(suite.__file__).parent / "conformance-suite"
    frontend_errors = check_frontend(root)
    tests = [t for t in suite.tests(root) if suite.is_well_formed(root, t)]
    runner = suite.Runner([], None, False, False)
    runner.implementation = suite.Implementation.PUREPY
    failed = 0
    for test, data in zip(tests, run(tests), strict=True):
        path = suite.main_module(test)
        py, pp = test.relative_to(root).parts[:2]
        if data.startswith("!"):
            errors = [data]
        else:
            actual = decode(data)
            errors = runner.check_run(path, actual, suite.PythonOutcome(py), pp == "undefined")
            if errors:
                errors.append(repr(actual.stdout))
        if errors:
            failed += 1
            print(test.relative_to(root), *errors)
    print(f"Rocq evaluation: {len(tests)-failed}/{len(tests)}")
    sys.exit(bool(failed or frontend_errors))


if __name__ == "__main__":
    main()
