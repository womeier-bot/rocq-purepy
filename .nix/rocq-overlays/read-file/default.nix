{ mkRocqDerivation, stdlib, rocq-core, version ? null }:
mkRocqDerivation {
  pname = "read-file";
  opam-name = "rocq-read-file";
  owner = "theorem-labs";
  repo = "rocq-read-file";
  inherit version;
  defaultVersion = "0.0.3";
  release."0.0.3".sha256 = "sha256-H2a5VRzcLCijUnSXMLSnGpD0HtvMxvWzWJyVmSnFg0E=";
  releaseRev = v: "v${v}";
  useDune = true;
  mlPlugin = true;
  buildInputs = [ rocq-core.ocamlPackages.ppx_optcomp ];
  propagatedBuildInputs = [ stdlib ];
}
