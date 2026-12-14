{
  format = "1.0.0";
  attribute = "purepy";
  default-bundle = "9.2";
  bundles."9.2".rocqPackages.rocq-core.override.version = "9.2";
  bundles."9.2".rocqPackages.coq.override.version = "9.2";
  bundles."9.2".rocqPackages.stdlib.override.version = "9.2.0";
  cachix.coq = {};
  cachix.coq-community = {};
}
