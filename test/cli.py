"""Exercise the installed OCaml executable independently of rocq compile."""
import subprocess
import sys
import tempfile
from pathlib import Path
import purepy_conformance as suite


def check(args, stdout="", status=0, stderr=""):
    proc = subprocess.run([sys.argv[1], *args], text=True, capture_output=True, timeout=30)
    if (proc.stdout, proc.returncode, proc.stderr) != (stdout, status, stderr):
        raise AssertionError(f"{args}: got {proc!r}, expected {(stdout, status, stderr)!r}")


check(["--fuel", "100", "test/even.py"], status=7, stderr="out of fuel\n")
check(["--fuel", "2000", "test/even.py"], "True\n")

with tempfile.TemporaryDirectory() as tmp:
    path = Path(tmp, "main.py")
    path.write_text("import sys\nprint(sys.argv[1])\nsys.exit(23)\n")
    check([path, "two words"], "two words\n", 23)
    path.write_text("print(2 + )\n")
    check([path], status=2, stderr=f"{path}:1:10: expected identifier\n")
    path.write_text("print(1)\nprint(7 // 0)\n")
    check([path], "1\n", 1, "ZeroDivisionError\n")
    path.write_text("print([x ** 2 for x in [1, 2, 3] if x > 1])\n")
    check([path], "[4, 9]\n")
    path.write_text("print(2 ** 80)\nprint(1.25 + 0.5)\n")
    check([path], "1208925819614629174706176\n1.75\n")

print("OCaml interpreter: 7/7")

# The CLI accepts a single source file. The Rocq suite also covers packages.
root = Path(suite.__file__).parent / "conformance-suite"
runner = suite.Runner([], None, False, False)
runner.implementation = suite.Implementation.PUREPY
exe = Path(sys.argv[1]).resolve()
total = 0
for path in suite.tests(root):
    if path.is_dir() or not suite.is_well_formed(root, path):
        continue
    args = path.with_suffix(".args")
    argv = args.read_text().splitlines() if args.exists() else []
    proc = subprocess.run([exe, path.name, *argv], cwd=path.parent, capture_output=True,
                          text=True, timeout=30)
    py, pp = path.relative_to(root).parts[:2]
    errors = runner.check_run(path, proc, suite.PythonOutcome(py), pp == "undefined")
    if errors:
        raise AssertionError(f"{path}: {errors}: {proc!r}")
    total += 1
if not total:
    raise AssertionError("no executable single-file tests found")
print(f"OCaml single-file conformance: {total}/{total}")
