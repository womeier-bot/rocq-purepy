# PurePy in Rocq

[![Rocq 9.1](https://github.com/womeier/rocq-purepy/actions/workflows/nix-action-9.1.yml/badge.svg)](https://github.com/womeier/rocq-purepy/actions/workflows/nix-action-9.1.yml)
[![Rocq 9.2](https://github.com/womeier/rocq-purepy/actions/workflows/nix-action-9.2.yml/badge.svg)](https://github.com/womeier/rocq-purepy/actions/workflows/nix-action-9.2.yml)

A Rocq mechanisation of [PurePy](https://github.com/purepy-org/purepy-spec),
a pure functional subset of Python. It includes a parser, big-step semantics,
a fuel-bounded evaluator and proofs of evaluator correctness and determinism.

**Status:** LLM-generated prototype. Do not depend on it yet.

## Meta

- Original authors ([Isabelle/HOL mechanisation](https://github.com/purepy-org/isabelle-purepy/tree/e2b6a3f7922919bdba30167db400537909a86f78)):
  - Roly Perera
  - Nikolaus Huber
- Maintainer: Wolfgang Meier ([**@womeier**](https://github.com/womeier))
- Compatible Rocq versions: 9.1 and 9.2
- Rocq namespace: `PurePy`
- Specification: [PurePy v0.27.12](https://github.com/purepy-org/purepy-spec/tree/932554e041d2314a68366ce4a1b55f456fa1aefe)

## Building and installation

### opam

Install PurePy from the [Rocq released repository](https://github.com/rocq-prover/opam/tree/master/released)
with [opam](https://opam.ocaml.org/doc/Install.html):

```sh
opam repo add rocq-released https://rocq-prover.org/opam/released
opam install rocq-purepy
```

### Nix

The pinned [coq-nix-toolbox](https://github.com/rocq-community/coq-nix-toolbox)
builds the library and checks the proofs:

```sh
nix-build                    # Rocq 9.2 (default)
nix-build --argstr bundle 9.1
```

See the [development guide](DEVELOPMENT.md) for examples, conformance tests
and limitations.
