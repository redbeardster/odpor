.PHONY: all clean

all: opdr-isabelle.pdf

opdr-isabelle.pdf: opdr-isabelle.tex
	xelatex -interaction=nonstopmode opdr-isabelle.tex
	xelatex -interaction=nonstopmode opdr-isabelle.tex

clean:
	rm -f opdr-isabelle.aux opdr-isabelle.log opdr-isabelle.out opdr-isabelle.toc opdr-isabelle.pdf
