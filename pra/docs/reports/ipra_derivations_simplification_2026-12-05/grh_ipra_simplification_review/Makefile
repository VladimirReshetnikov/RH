.PHONY: pdf figures audit check-patches clean

pdf:
	latexmk -xelatex -interaction=nonstopmode -halt-on-error grh_ipra_simplification_review.tex

figures:
	python3 tools/make_figures.py

audit:
	python3 tools/audit_grh.py "$(RH_REPO)" --out data

check-patches:
	python3 tools/check_candidate_patches.py "$(RH_REPO)"

clean:
	latexmk -c grh_ipra_simplification_review.tex
