#!/usr/bin/env python3
"""Compare finished observations printed by the Rust checker and the OCaml driver."""

import re
import sys


def observations(path):
    found = {}
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            if not line.startswith("OBS "):
                continue
            parts = line.split()
            name = parts[1]
            nums = tuple(re.findall(r"-?\d+", line.split("OBS ", 1)[1]))
            found.setdefault(name, set()).add(nums)
    return found


def cases(path):
    found = {}
    with open(path, encoding="utf-8") as handle:
        for line in handle:
            if not line.startswith("CASE "):
                continue
            fields = dict(item.split("=", 1) for item in line.split()[2:])
            found[line.split()[1]] = fields
    return found


def main():
    rust = observations(sys.argv[1])
    ocaml = observations(sys.argv[2])
    rust_cases = cases(sys.argv[1])
    ocaml_cases = cases(sys.argv[2])
    names = sorted(set(rust) | set(ocaml) | set(rust_cases) | set(ocaml_cases))
    failed = False
    for name in names:
        left = rust.get(name, set())
        right = ocaml.get(name, set())
        if left != right:
            failed = True
            print(f"DIFF {name}")
            print(f"  only rust: {sorted(left - right)}")
            print(f"  only ocaml: {sorted(right - left)}")
        else:
            rc = rust_cases.get(name, {})
            oc = ocaml_cases.get(name, {})
            print(
                f"SAME {name} observations={len(left)} "
                f"rust_bugs={rc.get('bugs')} ocaml_bugs={oc.get('bugs')} "
                f"rust_deadlocks={rc.get('deadlocks')} ocaml_deadlocks={oc.get('deadlocks')}"
            )
        rb = rust_cases.get(name, {}).get("bugs", "0") != "0"
        ob = ocaml_cases.get(name, {}).get("bugs", "0") != "0"
        rd = rust_cases.get(name, {}).get("deadlocks", "0") != "0"
        od = ocaml_cases.get(name, {}).get("deadlocks", "0") != "0"
        if rb != ob or rd != od:
            failed = True
            print(f"DIFF {name} bug_or_deadlock_presence")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
