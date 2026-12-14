let
  spec = import ../default.nix { inNixShell = false; };
  pkgs = spec.setup.instances."9.2".pkgs;
  suite = builtins.fetchTarball {
    url = "https://github.com/purepy-org/purepy-spec/archive/932554e041d2314a68366ce4a1b55f456fa1aefe.tar.gz";
    sha256 = "1n8ahjvlc1l42xgn5lcgqa7sw7s7hmkciam5yq8l60vzhl4q5yn2";
  };
  checker = pkgs.fetchurl {
    url = "https://github.com/purepy-org/isabelle-purepy/releases/download/v0.27.12/purepy-0.27.12-py3-none-any.whl";
    hash = "sha256-AWpzUFqt1CnUhdE+jgmV01rE95lNDdBL97dWUoSJVTQ=";
  };
in pkgs.mkShell {
  inputsFrom = [ spec ];
  packages = [ pkgs.python314 ];
  PYTHONPATH = "${suite}/src:${checker}";
}
