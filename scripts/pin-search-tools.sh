#!/usr/bin/env bash
# Copyright Amazon.com, Inc. or its affiliates. All Rights Reserved.
# SPDX-License-Identifier: MIT-0
# Print the PinnedAsset entries for rgTool and fdTool in LeanAgent/SearchTools.lean.
#
#   scripts/pin-search-tools.sh <ripgrep tag> <fd tag>      e.g. 16.0.0 v10.5.2
#
# For each platform lean-agent supports, downloads the release archive over HTTPS into a new
# temporary directory, checks its SHA-256 against the digest the GitHub release API reports
# (and, for ripgrep, the release's own .sha256 file), extracts it, and hashes the binary.
# Nothing downloaded is executed. Any mismatch stops the script.
set -euo pipefail

[[ $# -eq 2 ]] || { echo "usage: $0 <ripgrep tag> <fd tag>" >&2; exit 2; }
rg_tag=$1 fd_tag=$2
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

fetch() { curl --silent --show-error --fail --location --proto =https --proto-redir =https "$@"; }
sha() { shasum -a 256 "$1" | cut -d' ' -f1; }

# repo tag asset-prefix binary
pin() {
  local repo=$1 tag=$2 prefix=$3 binary=$4
  fetch -o "$work/release.json" "https://api.github.com/repos/$repo/releases/tags/$tag"
  for platform in aarch64-darwin x86_64-darwin aarch64-linux x86_64-linux; do
    local arch=${platform%-*} os=${platform#*-} target
    [[ $os == darwin ]] && target=$arch-apple-darwin || target=$arch-unknown-linux-musl
    local file=$prefix-$target.tar.gz
    fetch -o "$work/$file" "https://github.com/$repo/releases/download/$tag/$file"
    local archive digest
    archive=$(sha "$work/$file")
    digest=$(python3 -I -c 'import json,sys
for a in json.load(open(sys.argv[1]))["assets"]:
    if a["name"] == sys.argv[2]: print((a.get("digest") or "").removeprefix("sha256:"))' "$work/release.json" "$file")
    [[ $archive == "$digest" ]] || { echo "$file: SHA-256 $archive, but the release API says '$digest'" >&2; exit 1; }
    if [[ $repo == BurntSushi/ripgrep ]]; then
      fetch -o "$work/$file.sha256" "https://github.com/$repo/releases/download/$tag/$file.sha256"
      [[ $archive == "$(cut -d' ' -f1 "$work/$file.sha256")" ]] || { echo "$file: does not match $file.sha256" >&2; exit 1; }
    fi
    mkdir "$work/x-$file"
    tar xzf "$work/$file" -C "$work/x-$file"
    local bin=$work/x-$file/${file%.tar.gz}/$binary
    [[ -f $bin ]] || { echo "$file: no ${file%.tar.gz}/$binary inside" >&2; exit 1; }
    printf '    ⟨"%s", "%s",\n      "%s", "%s"⟩,\n' "$platform" "$file" "$archive" "$(sha "$bin")"
  done
}

echo "-- rgTool, tag := \"$rg_tag\""
pin BurntSushi/ripgrep "$rg_tag" "ripgrep-$rg_tag" rg
echo "-- fdTool, tag := \"$fd_tag\""
pin sharkdp/fd "$fd_tag" "fd-$fd_tag" fd
