{ mkRocqDerivation, rocq-core, stdlib, read-file, parseque, version ? null }:
mkRocqDerivation {
  pname = "purepy";
  inherit version;
  defaultVersion = null;
  useDune = true;
  nativeBuildInputs = with rocq-core.ocamlPackages; [ ocaml findlib ];
  buildInputs = [ rocq-core.ocamlPackages.zarith ];
  propagatedBuildInputs = [ stdlib read-file parseque ];
  doCheck = true;
  postCheck = ''
    dune runtest
    rocq check -silent -Q _build/default/theories PurePy PurePy.Correctness PurePy.Importer
  '';
  postInstall = ''
    test -s "$out"/lib/coq/*/user-contrib/PurePy/Correctness.vo
  '';
  meta.description = "Rocq syntax and executable semantics for PurePy";
}
