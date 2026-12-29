#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
out="$root/target/lift"
opdr="$root/target/release/opdr"
binlift="$root/target/release/binlift"

mkdir -p "$out"

lift_one() {
    name=$1
    shift
    gcc -g -O0 -pthread -o "$out/$name" "$root/examples/bin/$name.c"
    cp "$root/examples/bin/$name.props" "$out/$name.props"
    "$binlift" "$out/$name" -o "$out/$name.opdr" "$@"
    status=0
    "$opdr" check "$out/$name.opdr" > "$out/$name.out" || status=$?
    if [ "$status" -eq 2 ]; then
        echo "проверщик отверг $name" >&2
        cat "$out/$name.out" >&2
        exit 1
    fi
}

expect_case() {
    name=$1
    want=$2
    got=$(grep '^CASE ' "$out/$name.out" | sed 's/.*traces=/traces=/')
    if [ "$got" != "$want" ]; then
        echo "расхождение $name: получено '$got', ожидалось '$want'" >&2
        cat "$out/$name.out" >&2
        exit 1
    fi
    echo "SAME $name $want"
}

lift_one racy_increment
expect_case racy_increment "traces=4 bugs=2 deadlocks=0 pruned=0"

lift_one mutex_increment
expect_case mutex_increment "traces=2 bugs=0 deadlocks=0 pruned=0"

lift_one mutex_deadlock
expect_case mutex_deadlock "traces=2 bugs=0 deadlocks=1 pruned=0"

lift_one unlock_requires_owner
expect_case unlock_requires_owner "traces=0 bugs=0 deadlocks=1 pruned=0"

lift_one spinlock
expect_case spinlock "traces=12 bugs=0 deadlocks=0 pruned=14"

lift_one store_buffering
expect_case store_buffering "traces=3 bugs=0 deadlocks=0 pruned=0"
if grep -q 'regs=\[\[0\], \[0\]\]' "$out/store_buffering.out"; then
    echo "SC store buffering допускает оба нуля" >&2
    exit 1
fi
echo "SAME store_buffering_sc observations"

lift_one store_buffering --model tso --max-steps 20
mv "$out/store_buffering.out" "$out/store_buffering_tso.out"
expect_case store_buffering_tso "traces=4 bugs=0 deadlocks=0 pruned=0"
if ! grep -q 'OBS .* regs=\[\[0\], \[0\]\]' "$out/store_buffering_tso.out"; then
    echo "TSO store buffering не находит оба нуля" >&2
    cat "$out/store_buffering_tso.out" >&2
    exit 1
fi
echo "SAME store_buffering_tso observations"

lift_one tso_forward
expect_case tso_forward "traces=1 bugs=0 deadlocks=0 pruned=0"

lift_one tso_message
expect_case tso_message "traces=3 bugs=0 deadlocks=0 pruned=0"

lift_one jz_branch
expect_case jz_branch "traces=1 bugs=0 deadlocks=0 pruned=0"
