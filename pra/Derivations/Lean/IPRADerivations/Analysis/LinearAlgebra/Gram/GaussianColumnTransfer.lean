import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.LinearAlgebra.Gram.RowGramMixedHadamard
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.GaussianRationalProductWitness
import IPRADerivations.Analysis.RationalArithmetic.Spans.RankAndAnnihilators.GaussianRationalRightMapRank

/-! # Transfer a Gaussian column through a common left multiplication

A single column determines its weighted squared length regardless
of the width of the other matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 440000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Analysis.GaussianColumnTransfer

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalProductWitness (qnormSq_congr)
open GaussianRationalRightMapRank (rightMap right_map_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq_congr rationalLE_congr)
open TerminalRowGramDiagonal (diagonalValue norm_body_at)
open TerminalRowGramMixedHadamard (auxiliaryColumns subst_auxiliaryColumns)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B b N k l j t x r M : PTm n}

def agrees (A B b j t : PTm n) := Fm.all (lt (var 0) (Syn.shift b) ⟶
  cell (Syn.shift A) (var 0) (Syn.shift j) ≐ cell (Syn.shift B) (var 0) (Syn.shift t))

ipra_subst agrees [Syn.subst_shift,Syn.shift_subst,subst_cell]

theorem mapped (F : PTm n) (h : Γ ⊢[PRAAx] agrees A B N j t)
    (hj : Γ ⊢[PRAAx] lt j k) (ht : Γ ⊢[PRAAx] lt t l) :
    Γ ⊢[PRAAx] agrees (rightMap F A b N k) (rightMap F B b N l) b j t := by
  unfold agrees
  ipra_enter [hi] with [h,hj,ht] using [subst_agrees,subst_cell,GaussianRationalRightMapRank.subst_rightMap]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi ht).eqSymm)
  unfold scalarDot
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hy] with [h] using [subst_agrees,subst_scalarData]
  ipra_specialize h at (var 0) as e with [hy] using [agrees]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (.eqRefl _) e).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem diagonal (w : PTm 2) (x : PTm n) (h : Γ ⊢[PRAAx] agrees A B b j t) :
    Γ ⊢[PRAAx] diagonalValue w A b x j ≐ diagonalValue w B b x t := by
  apply RationalFiniteSum.sum_ext
  ipra_enter [hi] with [h] using [subst_agrees]
  ipra_specialize h at (var 0) as e with [hi] using [agrees]
  have d := (norm_body_at w _ (Syn.shift x) _ (var 0)).eqTrans
    ((multiply_congr (.eqRefl _) (qnormSq_congr e)).eqTrans (norm_body_at w _ _ _ _).eqSymm)
  exact rationalEq_congr d.eqSymm (.eqRefl _) (.eqRefl _)

theorem auxiliary {w : PTm 2}
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift k) ⟶ le (Syn.shift r) (var 0) ⟶
      agrees (Syn.shift A) (Syn.shift B) (Syn.shift b) (var 0) (var 0)))
    (u : Γ ⊢[PRAAx] auxiliaryColumns w B b k r x M) :
    Γ ⊢[PRAAx] auxiliaryColumns w A b k r x M := by
  unfold auxiliaryColumns
  ipra_enter [hj,late] with [u] using [subst_auxiliaryColumns]
  ipra_specialize u at (var 0) as bound with [hj,late] using [auxiliaryColumns]
  have e := (h.allOpen.wk.wk.impE hj).impE late
  exact rationalLE_congr (diagonal w _ e).eqSymm (.eqRefl _) bound

#print axioms mapped
#print axioms diagonal
#print axioms auxiliary

end LeanProofs.IPRA.Analysis.GaussianColumnTransfer
