# PurePy in Rocq

Rocq AST and executable big-step dynamic semantics, following
[isabelle-purepy](https://github.com/purepy-org/isabelle-purepy/tree/e2b6a3f7922919bdba30167db400537909a86f78)
and [PurePy v0.27.12](https://github.com/purepy-org/purepy-spec/tree/932554e041d2314a68366ce4a1b55f456fa1aefe).

## Nix builds and CI

The pinned [coq-nix-toolbox](https://github.com/rocq-community/coq-nix-toolbox)
provides a development shell and installable `purepy` package. From this
directory:

```sh
nix-shell                         # default: Rocq 9.1
nix-build --argstr bundle 9.1 --argstr job purepy
nix-build --argstr bundle 9.2 --argstr job purepy
```

Toolbox picks up Git-tracked sources. Stage new files before building.
The GitHub Actions matrix runs both bundles on pushes, pull requests and
manual dispatch. Each builds all examples, runs `rocq check`, installs the
library under `PurePy` and checks the installed proof artifact. Cachix is
read-only and needs no repository secrets.

## Run

With Rocq 9.1.1 and its standard library:

```sh
make check
rocq repl -Q theories PurePy
```

The [Parseque](https://github.com/rocq-community/parseque) Makefile generates
`Makefile.rocq` from `_RocqProject`. List new files under `theories/` there.
`make check` runs Rocq's `validate` target.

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

## Model

- `Syntax.v`: located patterns, expressions, qualifiers, statements, mutually
  recursive functions, types, dataclasses, imports and modules.
- `Values.v`, `Patterns.v`: values, primitive operations, matching and scope.
  Environments are association lists with the newest binding first.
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

The input is an AST assumed to have passed static checking. There is no
source parser, type checker or PyLB extraction bridge. The proofs relate the
Rocq evaluator to the Rocq judgement; they do not establish equivalence to
Isabelle or conformance to the entire Python suite.

Strings use Rocq bytes, so indexing and length differ for multibyte Unicode.
Floating-point arithmetic uses Rocq binary64; large integer division,
power, non-finite values and overflow can differ from the reference.
The loader supports acyclic imports with explicit parent modules and a
small predefined environment. Class bases must already be in scope.
Type arguments are erased at runtime. Fuel counts recursive premises,
not the cost of constructing collections or performing arithmetic.
