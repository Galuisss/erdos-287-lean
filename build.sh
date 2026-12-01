#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
lake exe cache get
lake build Erdos287 Erdos287.ClassicalDI.FinalAudit
