{ mkRocqDerivation, rocq-core, stdlib, read-file, python314, fetchurl, version ? null }:
mkRocqDerivation {
  pname = "purepy";
  inherit version;
  defaultVersion = null;
  nativeBuildInputs = [ rocq-core.ocamlPackages.findlib ];
  propagatedBuildInputs = [ stdlib read-file ];
  doCheck = true;
  checkTarget = "check";
  nativeCheckInputs = [ python314 ];
  postCheck = ''
    PYTHONPATH="${import ../../../test/fixtures.nix { inherit fetchurl; }}" python3 test/conformance.py
  '';
  postInstall = ''
    test -s "$out"/lib/coq/*/user-contrib/PurePy/Correctness.vo
  '';
  meta.description = "Rocq syntax and executable semantics for PurePy";
}
