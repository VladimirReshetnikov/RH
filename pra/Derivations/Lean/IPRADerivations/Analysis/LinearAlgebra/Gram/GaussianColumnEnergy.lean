import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramDiagonal
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness

/-! # Transfer a weighted squared norm between pointwise equal columns -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianColumnEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramDiagonal (diagonalValue norm_body_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalProductWitness (qnormSq_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B b i j : PTm n}

theorem of_cells (w : PTm 2) (x : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift b) ⟶
      cell (Syn.shift A) (var 0) (Syn.shift i) ≐ cell (Syn.shift B) (var 0) (Syn.shift j))) :
    Γ ⊢[PRAAx] diagonalValue w A b x i ≐ diagonalValue w B b x j := by
  apply RationalFiniteSum.sum_ext
  ipra_enter [hu]
  ipra_scope u sh Δ shifting [A,B,i,j,x]
  have e := (norm_body_at w A' x' i' u).eqTrans
    ((multiply_congr (.eqRefl _) (qnormSq_congr (h.allOpen.wk.impE hu))).eqTrans
      (norm_body_at w B' x' j' u).eqSymm)
  exact rationalEq_congr e.eqSymm (.eqRefl _) (.eqRefl _)

#print axioms of_cells

end LeanProofs.IPRA.Analysis.GaussianColumnEnergy
