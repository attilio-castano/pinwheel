# The precheck's Nix KLayout pin from tt-support-tools@18d8371.
# Use an empty build context. The parent is the retained arm64 CAD image.
FROM ghcr.io/librelane/librelane@sha256:5825633bea1f9cbc705ece2de2bc31de6e4ec83d233739205a0f265ef9d92f92
RUN nix-build --out-link /tt-precheck-klayout -E '(import (fetchTarball "https://github.com/NixOS/nixpkgs/archive/ffa10e26ae11d676b2db836259889f1f571cb14f.tar.gz") {}).klayout'
ENV PATH=/tt-precheck-klayout/bin:${PATH}
RUN klayout -v
