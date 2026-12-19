{ mkRocqDerivation, stdlib, version ? null }:
mkRocqDerivation {
  pname = "parseque";
  owner = "rocq-community";
  inherit version;
  defaultVersion = "0.3.2";
  release."0.3.2".sha256 = "0x3f1nkhyi1hq1w922256dzgysprdnmh7sl1y25w33jvbpg6599g";
  releaseRev = v: "v${v}";
  propagatedBuildInputs = [ stdlib ];
}
