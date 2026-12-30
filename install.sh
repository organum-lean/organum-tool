#!/bin/sh
# Installs organum and what it needs on macOS and Linux: Lean and uv, each only if it is missing. Nothing here needs an administrator.
#   curl -LsSf https://raw.githubusercontent.com/organum-lean/organum-tool/main/install.sh | sh
# To install another version, set ORGANUM_VERSION to a branch, tag or commit first.
set -eu
PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"; export PATH
has() { command -v "$1" >/dev/null 2>&1; }

if ! git --version >/dev/null 2>&1; then      # macOS has a `git` that only offers to install it
  echo "Install Git first: \`xcode-select --install\` on macOS, \`sudo apt install git\` on Debian or Ubuntu. Then run this again." >&2; exit 1
fi
if ! has lake; then
  echo "Installing Lean ..."
  curl -LsSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
fi
# Try Lean once, in the version that organum uses, before anything else is installed
lean=$(curl -LsSf "https://raw.githubusercontent.com/organum-lean/organum-tool/${ORGANUM_VERSION:-main}/organum/core/lean-toolchain")
if has elan; then
  elan toolchain list | grep -qF "${lean##*:}" || echo "Downloading Lean itself, about 690 MB. This can take some minutes ..."
  elan run --install "$lean" lean --version || { echo "Lean could not be downloaded, or it can't start on this computer. What it says is above. organum was not installed." >&2; exit 1; }
fi
if ! has uv; then
  echo "Installing uv, which brings its own Python ..."
  curl -LsSf https://astral.sh/uv/install.sh | sh
fi
echo "Installing organum ..."
uv tool install --force --python 3.13 "git+https://github.com/organum-lean/organum-tool@${ORGANUM_VERSION:-main}"
uv tool update-shell || true
printf '\nReady. Open a new terminal, go to the folder where you keep your work, and run:\n\n  organum new Ponds --called "Your name"\n\n'
