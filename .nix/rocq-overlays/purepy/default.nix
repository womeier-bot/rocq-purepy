{ mkRocqDerivation, rocq-core, stdlib, read-file, version ? null }:
mkRocqDerivation {
  pname = "purepy";
  inherit version;
  defaultVersion = null;
  nativeBuildInputs = [ rocq-core.ocamlPackages.findlib ];
  propagatedBuildInputs = [ stdlib read-file ];
  doCheck = true;
  checkTarget = "check";
  meta.description = "Rocq syntax and executable semantics for PurePy";
}
