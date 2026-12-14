{
  format = "1.0.0";
  attribute = "purepy";
  default-bundle = "9.1";
  bundles."9.1".rocqPackages.rocq-core.override.version = "9.1";
  bundles."9.2".rocqPackages.rocq-core.override.version = "9.2";
  cachix.coq = { };
  cachix.coq-community = { };
}
