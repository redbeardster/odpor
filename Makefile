.PHONY: all proofs theory-pdfs semantics cover synth lift verify clean

all: verify

proofs:
	isabelle build -D formal

theory-pdfs: proofs
	isabelle document -d formal -o document=pdf Opdr

semantics: proofs
	$(MAKE) -C z compare

cover: semantics
	cargo run --quiet --release --bin opdr -- --outcomes > rust-outcomes.txt
	cargo run --quiet --release --bin zcheck -- --cover rust-outcomes.txt z/z-outcomes.txt

refine:
	cargo build --quiet --release --bin opdr
	./target/release/opdr --refine-traces

synth: proofs
	cargo run --quiet --release --bin zgen
	cargo run --quiet --release --bin zrun > gen-outcomes.txt
	cargo run --quiet --release --bin opdr -- --outcomes > rust-outcomes.txt
	cargo run --quiet --release --bin zrun -- --compare gen-outcomes.txt rust-outcomes.txt

lift:
	cargo build --quiet --release --bin opdr --bin binlift
	sh examples/bin/check_lift.sh
	sh examples/go/check_lift.sh
	sh examples/rust/check_lift.sh
	sh examples/java/check_lift.sh

verify: cover refine synth
	cargo test --quiet
	$(MAKE) lift

clean:
	rm -f rust-outcomes.txt gen-outcomes.txt
	$(MAKE) -C z clean
	$(MAKE) -C ocaml clean
