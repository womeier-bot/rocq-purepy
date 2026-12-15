This is an LLM generated prototype, do not depend on it yet.

# PurePy in Rocq

Rocq AST and executable big-step dynamic semantics, following
[isabelle-purepy](https://github.com/purepy-org/isabelle-purepy/tree/e2b6a3f7922919bdba30167db400537909a86f78)
and [PurePy v0.27.12](https://github.com/purepy-org/purepy-spec/tree/932554e041d2314a68366ce4a1b55f456fa1aefe).

## Nix builds and CI

The pinned [coq-nix-toolbox](https://github.com/rocq-community/coq-nix-toolbox)
provides a development shell and installable `purepy` package. From this
directory:

```sh
nix-build
```

Toolbox picks up Git-tracked sources. Stage new files before building.
GitHub Actions runs the Rocq 9.2 Nix build on pushes, pull requests and
manual dispatch. It builds all examples, runs `rocq check`, installs the
library under `PurePy` and checks the installed proof artifact. Cachix is
read-only and needs no repository secrets.

## Development

Enter the pinned Rocq 9.2 shell to check local edits and run examples:

```sh
nix-shell
make check
rocq repl -Q theories PurePy
```

The Makefile from [Parseque](https://github.com/rocq-community/parseque)
generates `Makefile.rocq` from `_RocqProject`. List new theories there.
`make check` delegates to Rocq's `validate` target.

```coq
From PurePy Require Import Programs Correctness.
Open Scope Z_scope.
Definition integer n := here (ExprLiteral (LitInt n)).
Compute run_expr 10 builtins (ExprBinOp BOpFloorDiv (integer (-7)) (integer 3)).
(* Some (Val (VLit (LitInt (-3)))) *)
Print Assumptions run_correct.
Print Assumptions deterministic.
```

`here` supplies a dummy source position. Use `At (line,column) e` to retain
source locations. `theories/Examples.v` contains complete programs, including AST
translations of `dict_comp_guard.py` and `comp_over_tuple.py` from the
upstream `python-succeeds/agrees` suite.

## Import a Python file

From the repository root in `nix-shell`, after `make`:

```coq
From PurePy Require Import Importer.
From PurePy Extra Dependency "even.py" as even_file.
ReadFileString even_file As raw.
Compute import_program raw.
Eval vm_compute in run_source 2000 raw [].
```

`ReadFileString "path/to/module.py" As raw.` also works. The plugin
only reads bytes. The Gallina lexer and parser return `Parsed` or
`ParseError (line,column) message`. `import_modules` accepts a list of
module names and primitive strings, including `Simple "__main__"`.
Supply package parents explicitly, with empty source for namespace packages.

## Conformance

```sh
nix-shell --pure test/shell.nix --run 'make all && python3 test/conformance.py'
```

The test environment pins the same PurePy v0.27.12 suite used by
`isabelle-purepy`. The runner checks all 896 frontend classifications and
diagnostics with the **Isabelle-generated checker**. Independently, it
reads the 355 executable cases with `rocq-read-file`, parses and evaluates
them in Rocq, and compares output, exit status, exceptions and undefined
behavior using the upstream runner. `theories/ImportTests.v` also checks
the [Isabelle fuel fixture](https://github.com/purepy-org/isabelle-purepy/blob/e2b6a3f7922919bdba30167db400537909a86f78/test/out-of-fuel/main.py)
with insufficient and sufficient fuel.

## Model (`theories/`)

- `Syntax.v`: located patterns, expressions, qualifiers, statements, mutually
  recursive functions, types, dataclasses, imports and modules.
- `Values.v`, `Patterns.v`: values, primitive operations, matching and scope.
  Environments are association lists with the newest binding first.
- `Primitives.v`: opt-in Rocq runtime operations. `runtime_env` links
  curried functions for uint63, binary64, primitive byte strings and
  persistent arrays. They are absent from ordinary PurePy builtins.
  `PrimitiveTests.v` proves the read-after-write, unchanged-index and
  out-of-bounds rules for the Rocq model, using Stdlib `PArray` laws.
- `Semantics.v`: `expr_rule` and `stmt_rule` specify recursive premises as
  trees. `derives` gives finite derivations, and `run` interprets the same
  trees with a depth bound. `None` means exhausted fuel. `Some Stuck` means
  no applicable rule; `Aborts` records a language-level termination reason.
  Statement outcomes pair printed values with assignments, a return or failure.
- `Programs.v`: `run_program fuel modules argv` starts at `Simple "__main__"`.
  Supply the entire `sys.argv` list. Normal exit is `Aborts (SystemExit 0)`.
- `Correctness.v`: soundness, eventual completeness and determinism for all
  rule trees, including `eval_expr`, `eval_stmt` and `eval_program`.

## Scope

The Rocq interpreter assumes statically checked programs. The importer
supports a subset of Python syntax, including one physical line per statement
header and simple quoted strings without escapes. It is not a type checker.
The proofs relate the Rocq evaluator to the Rocq judgement; they do not
establish equivalence to Isabelle or correctness of the parser.

Strings use Rocq bytes, so indexing and length differ for multibyte Unicode.
Floating-point arithmetic uses Rocq binary64; power, non-finite values and
overflow can differ from the reference.
The loader supports acyclic imports with explicit parent modules and a
small predefined environment. Class bases must already be in scope.
Type arguments are erased at runtime. Fuel counts recursive premises,
not the cost of constructing collections or performing arithmetic.
