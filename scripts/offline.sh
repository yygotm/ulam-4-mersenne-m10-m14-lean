#!/usr/bin/env bash
set -euo pipefail
m=$1
stage=$2
case "$m" in
  10|11|12|13) profile=m10-13; limit=8589934592 ;;
  14) profile=m14; limit=25769803776 ;;
  *) exit 2 ;;
esac
if [ "$m" = 14 ]; then
  test "$stage" = all
  if [ "${3:-}" != measured ]; then
    exec python3 -B /src/scripts/measure-14.py bash "$0" "$m" "$stage" measured
  fi
fi
test "$(cat /sys/fs/cgroup/memory.max)" = "$limit"
test "$(cat /sys/fs/cgroup/memory.swap.max)" = 0
test "$(cat /sys/class/net/lo/type)" = 772
test "$(ls /sys/class/net)" = lo

work=$(mktemp -d)
cd "$work"
printf '2b7ab1ed8b92d2e6abfaf41344823b510064dbc9c0260cac73eb496ab2dea6eb  /lean-release.tar.zst\n' | sha256sum -c -
gcc -O2 /src/scripts/extract-zstd.c -lzstd -o "$work/unzstd"
"$work/unzstd" < /lean-release.tar.zst | tar xf -
export PATH="$work/lean-4.36.0-linux/bin:$PATH"
export LEAN_NUM_THREADS=2

mkdir build
cd build
cp /src/formalization/common/*.lean /src/formalization/"$profile"/*.lean .
cp /src/formalization/lean-toolchain /src/formalization/"$profile"/lakefile.toml /src/formalization/"$profile"/lake-manifest.json .
test ! -e .lake
lean --version
lake --version
echo "CLEAN BUILD .lake absent memory.max=$(cat /sys/fs/cgroup/memory.max) memory.swap.max=$(cat /sys/fs/cgroup/memory.swap.max) network=lo"
if [ "$m" = 14 ]; then
  cp /src/scripts/audit-14-wide.sh .
  bash -n audit-14-wide.sh
  exec bash ./audit-14-wide.sh
fi
cp /src/scripts/audit.sh /src/scripts/measure.py .
bash -n audit.sh
exec python3 -B ./measure.py bash ./audit.sh "$m" "$stage"
