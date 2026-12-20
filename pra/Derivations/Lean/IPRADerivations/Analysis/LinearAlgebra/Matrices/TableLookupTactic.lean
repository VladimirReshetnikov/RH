import IPRADerivations.Analysis.Polynomials.Elimination.Vandermonde.GaussianRationalFiberVandermonde
import IPRADerivations.Core.EvalTactics

/-! # Reading a bounded entry of a coded table -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open GaussianRationalFiberVandermonde (table_lookup)

/-- `ipra_table hi hj [body]` reads an entry of a table on the left side of
an iPRA equality. The bounds `hi` and `hj` prove that the row and column are
in range. The goal determines the generator, dimensions and parameter.
The optional list gives `ipra_eval` definitions or substitution lemmas
for evaluating the generator at these indices. Any remaining equality
can be proved separately. -/
syntax "ipra_table " term:max ppSpace term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| ipra_table $hi $hj $[[$ls,*]]?) =>
    `(tactic| (
      -- Infer the table and indices before checking the bounds. A swapped
      -- proof then fails on the inequality without unfolding the table.
      refine (table_lookup _ _ _ _ _ _ ?_ ?_).eqTrans ?_
      · exact $hi
      · exact $hj
      -- A symbolic binary program survives evaluation as a substitution
      -- vector. Restore its two arguments so pair simplification can
      -- reach projections inside them using subst_inst2.
      ipra_eval $[[$ls,*]]? <;> try (
        simp only [← inst2.eq_def]
        ipra_pair_simp $[using [$ls,*]]?)))

end LeanProofs.IPRA.Analysis
