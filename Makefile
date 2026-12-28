.PHONY: all proofs semantics cover verify clean

all: verify

proofs:
	isabelle build -D formal

semantics: proofs
	$(MAKE) -C z compare

cover: semantics
	cargo run --quiet --release --bin opdr -- --outcomes > rust-outcomes.txt
	cargo run --quiet --release --bin zcheck -- --cover rust-outcomes.txt z/z-outcomes.txt

refine:
	cargo build --quiet --release --bin opdr
	./target/release/opdr --refine-traces

verify: cover refine
	cargo test --quiet

clean:
	rm -f rust-outcomes.txt
	$(MAKE) -C z clean
	$(MAKE) -C ocaml clean
