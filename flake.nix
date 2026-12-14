{
  outputs =
    { self }:
    let
      toolbox = builtins.fetchGit {
        url = "https://github.com/coq-community/coq-nix-toolbox.git";
        ref = "master";
        rev = import ./.nix/coq-nix-toolbox.nix;
      };
      nixpkgs = import "${toolbox}/.nix/nixpkgs.nix";
      systems = [
        "x86_64-linux"
        "aarch64-linux"
        "x86_64-darwin"
        "aarch64-darwin"
      ];
    in
    {
      devShells = (import "${nixpkgs}/lib").genAttrs systems (
        system:
        let
          pkgs = import nixpkgs { inherit system; };
        in
        {
          default = pkgs.mkShell {
            packages = with pkgs.rocqPackages_9_1; [
              rocq-core
              stdlib
            ];
          };
        }
      );
    };
}
