.PHONY: all compare clean

ZSRC=../src/bin/zcheck.rs ../src/zcheck/mod.rs ../src/zcheck/eval.rs ../src/zcheck/driver.rs ../src/zcheck/compare.rs ../src/zcheck/cover.rs

all: compare

z-outcomes.txt: ../docs/z/opdr.zed $(ZSRC)
	cargo run --quiet --release --manifest-path ../Cargo.toml --bin zcheck > z-outcomes.txt

compare: z-outcomes.txt
	$(MAKE) -C ../ocaml compare_outcomes
	../ocaml/compare_outcomes > ocaml-outcomes.txt
	cargo run --quiet --release --manifest-path ../Cargo.toml --bin zcheck -- --compare z-outcomes.txt ocaml-outcomes.txt

clean:
	rm -f z-outcomes.txt ocaml-outcomes.txt
