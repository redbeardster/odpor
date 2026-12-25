.PHONY: all export compare clean

OCAML=ocamlopt
SRC=opdr_export.ml driver.ml

all: compare_outcomes

opdr_export.ml:
	isabelle build -D ../formal
	isabelle export -d ../formal -n -O export-tmp -x 'Opdr.Opdr_Export:code/opdr_export.ocaml' Opdr
	cp export-tmp/Opdr.Opdr_Export/code/opdr_export.ocaml opdr_export.ml

compare_outcomes: $(SRC)
	$(OCAML) -o compare_outcomes $(SRC)

export: opdr_export.ml

compare: compare_outcomes
	cargo run --quiet --manifest-path ../Cargo.toml -- --outcomes > rust-outcomes.txt
	./compare_outcomes > ocaml-outcomes.txt
	python3 compare_obs.py rust-outcomes.txt ocaml-outcomes.txt

clean:
	rm -rf export-tmp compare_outcomes *.cmx *.cmi *.o rust-outcomes.txt ocaml-outcomes.txt
