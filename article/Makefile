.PHONY: all charis clean

all: odpor.pdf odpor-charis.pdf

odpor.pdf: odpor.tex
	xelatex -interaction=nonstopmode odpor.tex
	xelatex -interaction=nonstopmode odpor.tex

odpor-charis.pdf: odpor.tex odpor-charis.tex
	xelatex -interaction=nonstopmode -jobname=odpor-charis odpor-charis.tex
	xelatex -interaction=nonstopmode -jobname=odpor-charis odpor-charis.tex

clean:
	rm -f odpor.aux odpor.log odpor.out odpor.toc odpor.pdf
	rm -f odpor-charis.aux odpor-charis.log odpor-charis.out odpor-charis.toc odpor-charis.pdf
