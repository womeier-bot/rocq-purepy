# Align the compiler, Stdlib and plugin ABI with the Rocq 9.2 extraction toolchain.
builtins.fetchTarball {
  url = "https://github.com/NixOS/nixpkgs/archive/2786a2a72088ecf32aea5b3ec52099e6a7cff78f.tar.gz";
  sha256 = "sha256-f/VVvxf5RsQgWVhUtefoca5ktVg0DA2bnkMOcmSnozo=";
}
