#!/bin/sh
set -eu

root=$(CDPATH= cd -- "$(dirname "$0")/../.." && pwd)
out="$root/target/lift-rust"
opdr="$root/target/release/opdr"
binlift="$root/target/release/binlift"

mkdir -p "$out"

lift_one() {
    name=$1
    rustc -g -C opt-level=0 -o "$out/$name" "$root/examples/rust/$name.rs"
    cp "$root/examples/rust/$name.props" "$out/$name.props"
    "$binlift" "$out/$name" -o "$out/$name.opdr"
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
    echo "SAME rust $name $want"
}

lift_one racy_increment
expect_case racy_increment "traces=4 bugs=2 deadlocks=0 pruned=0"

lift_one mutex_increment
expect_case mutex_increment "traces=2 bugs=0 deadlocks=0 pruned=0"

lift_one mutex_deadlock
expect_case mutex_deadlock "traces=2 bugs=0 deadlocks=1 pruned=0"

lift_one jz_branch
expect_case jz_branch "traces=1 bugs=0 deadlocks=0 pruned=0"

lift_one store_buffering
expect_case store_buffering "traces=3 bugs=0 deadlocks=0 pruned=0"
if grep -q 'regs=\[\[0\], \[0\]\]' "$out/store_buffering.out"; then
    echo "SC store buffering допускает оба нуля" >&2
    exit 1
fi
echo "SAME rust store_buffering observations"

lift_one spinlock
expect_case spinlock "traces=32 bugs=0 deadlocks=0 pruned=14"
