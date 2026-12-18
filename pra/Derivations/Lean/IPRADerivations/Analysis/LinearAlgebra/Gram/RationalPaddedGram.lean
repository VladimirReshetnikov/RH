import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEmbeddedGram
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPaddedBasis

/-! # Selected Gram determinant after adjoining coordinate columns

The selected columns of the completion acquire only zero rows.
The original rectangular matrix therefore determines their entire
Gram matrix, even when the selected columns are dependent. -/

set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalPaddedBasis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowGramPivotOrder (determinantValue)
open LeanProofs.IPRA.Foundations.FiniteSetCoproducts (monus_lt)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices
open RationalBlockTriangular
open RationalGaussianEmbedding (embed_congr subst_embed)
open RationalGaussianProduct (embeds embedRow subst_embeds at_cell unit_gram transfer determinant_exact)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B X r v : PTm n}

theorem pad_gram (B X r v : PTm n) :
    let Y := vcatMat B (zeroMat v r) X v r
    Γ ⊢[PRAAx] matEq (matMul (transpose Y (X+v) r) Y r (X+v) r)
      (matMul (transpose B X r) B r X r) r r := by
  intro Y
  refine matEq_trans (matMul_congr_left Y r (X+v) r (transpose_vcatMat B (zeroMat v r) X v r)) ?_
  refine matEq_trans (matMul_hcat_vcat _ _ B (zeroMat v r) r X v r) ?_
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matMul_zero_right _ _ _ _))
    (matAdd_zero_right _ _ _)

theorem selected_cell (B : PTm n) {i j : PTm n}
    (hr : Γ ⊢[PRAAx] le r v) (hi : Γ ⊢[PRAAx] lt i (X+v)) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (vcatMat B (zeroMat v r) X v r) i j ≐ cell (completed B X r v) i j := by
  ipra_cases lt_or_le i X as [up,dn] with [hr,hi,hj]
  · exact (vcatMat_top _ _ _ _ _ _ _ up hj).eqTrans (top B v up hj hr).eqSymm
  have h := monus_lt dn hi
  refine (vcatMat_bot _ _ _ _ _ _ _ dn hi hj).eqTrans
    ((zeroMat_at _ _ _ _ h hj).eqTrans (Prf.eqTrans (bottom B X h hj hr).eqSymm ?_))
  ipra_rw [← eq_add_of_le dn] using [subst_cell]

theorem selected_embeds (hr : Γ ⊢[PRAAx] le r v)
    (h : Γ ⊢[PRAAx] embeds (completed B X r v) A (X+v) v) :
    Γ ⊢[PRAAx] embeds (vcatMat B (zeroMat v r) X v r) A (X+v) r := by
  unfold embeds embedRow
  ipra_enter [hi,hj] with [hr,h] using [subst_vcatMat,subst_zeroMat,subst_embed,subst_cell,
    subst_embeds,subst_completed]
  exact (embed_congr (selected_cell _ hr hi hj)).eqTrans (at_cell h hi (lt_of_lt_of_le hj hr))

theorem selected_determinant (x : PTm n) (hr : Γ ⊢[PRAAx] le r v)
    (h : Γ ⊢[PRAAx] embeds (completed B X r v) A (X+v) v) :
    Γ ⊢[PRAAx] determinantValue one A (X+v) r x ≐ determinant (matMul (transpose B X r) B r X r) r :=
  determinant_exact (transfer (unit_gram x (selected_embeds hr h)) (pad_gram B X r v))

#print axioms pad_gram
#print axioms selected_embeds
#print axioms selected_determinant

end LeanProofs.IPRA.Analysis.RationalPaddedBasis
