{
  mkRocqDerivation,
  stdlib,
  version ? null,
}:
mkRocqDerivation {
  pname = "purepy";
  inherit version;
  defaultVersion = null;
  propagatedBuildInputs = [ stdlib ];
  doCheck = true;
  checkTarget = "check";
  meta.description = "Rocq syntax and executable semantics for PurePy";
}
