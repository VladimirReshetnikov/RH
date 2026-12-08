# How `IPRADerivations` proves theorems in iPRA

Back to [`pra/docs/reports/README.md`](../README.md).

**PDF:** [`report.pdf`](report.pdf) | **Source:** [`report.tex`](report.tex)

## What this report covers

This report describes the general architecture of iPRA proofs in [`pra/Derivations/Lean/IPRADerivations/`](../../../Derivations/Lean/IPRADerivations/README.md). Starting from the embedded deduction rules (`Prf PRAAx`) and arithmetic axioms of [`ConciseIPRA`](../../../ConciseIPRA/README.md), it walks through the methods used to formalize mathematics inside that calculus:

- pairing, bounded search, and bounded Boolean reflection;
- provable-equality quotients (`Q Γ`), the ring of differences (`Groth (Q Γ)`), and ring/inequality certificates (`ipra_ring`, `ipra_le`, `ipra_zle`);
- numeral evaluation of primitive recursive programs;
- finite-observation compilers and transport between presentations;
- worked examples ranging from commutativity of addition through Cayley–Hamilton, polynomial roots (FTA), and the Prime Number Theorem.

Its central conceptual distinction is used across all other reports in this repository: a numerical input quantified *inside* iPRA, a Lean parameter generating an external *family* of proofs (schema), and a mathematical *premise* that a conditional theorem still requires from its caller are three different things, readable directly from a declaration's Lean type.

## Files and building

- [`report.tex`](report.tex) — single-file LaTeX source (pinned to commit `98825ce55271` on the title page).
- [`report.pdf`](report.pdf) — compiled PDF.

Rebuild with `pdflatex report.tex` (two passes). No scripts or Lean builds are required.
