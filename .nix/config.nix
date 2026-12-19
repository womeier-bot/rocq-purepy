{
  format = "1.0.0";
  attribute = "purepy";
  default-bundle = "9.2";
  bundles."9.1".push-branches = [ "main" ];
  bundles."9.2".push-branches = [ "main" ];
  bundles."9.3".push-branches = [ "main" ];
  bundles."9.1".rocqPackages.purepy-testing.job = "rocq-purepy-testing";
  bundles."9.2".rocqPackages.purepy-testing.job = "rocq-purepy-testing";
  bundles."9.3".rocqPackages.purepy-testing.job = "rocq-purepy-testing";
  bundles."9.1".rocqPackages.rocq-core.override.version = "9.1";
  bundles."9.1".rocqPackages.stdlib.override.version = "9.1.0";
  bundles."9.2".rocqPackages.rocq-core.override.version = "9.2";
  bundles."9.2".rocqPackages.stdlib.override.version = "9.2.0";
  bundles."9.3".rocqPackages.rocq-core.override.version = "9.3";
  bundles."9.3".rocqPackages.stdlib.override.version = "9.2.0";
  cachix.coq = {};
  cachix.coq-community = {};
}
