import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalCertifiedRowRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalFullRowInverse

/-! # Full computed row rank passes to every prefix

Keep the table code and read the first v rows. The first v columns
of the computed right inverse still give the identity there. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.GaussianRationalFullRowInverse

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalCertifiedRowRank (rank_of_right_inverse)
open GaussianRationalFiberVandermonde (delta delta_canonical subst_delta)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRightInverseRank (identityCells identityRow)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianTranslatedNonconstant (recode_congr recode_eq subst_recode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B R s v i j : PTm n}

private theorem prefix_cell (fit : Γ ⊢[PRAAx] le v R)
    (h : Γ ⊢[PRAAx] rank (transpose B R s) s R ≐ R)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] cell (rightMap B (inverse B R s) v s v) i j ≐ delta i j := by
  have a := lt_of_lt_of_le hi fit
  have b := lt_of_lt_of_le hj fit
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    ((right_map_cell _ _ _ _ _ _ _ a b).eqSymm.eqTrans (inverse_cell _ _ _ _ _ h a b))

theorem prefix_rank (fit : Γ ⊢[PRAAx] le v R)
    (h : Γ ⊢[PRAAx] rank (transpose B R s) s R ≐ R) :
    Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v := by
  apply rank_of_right_inverse B (inverse B R s) v s
  unfold identityCells identityRow
  ipra_enter [hi,hj] with [fit,h] using [subst_rightMap,subst_inverse,subst_rank,
    subst_transpose,subst_recode,subst_cell,subst_delta]
  exact (recode_congr (prefix_cell fit h hi hj)).eqTrans (recode_eq _ (delta_canonical _ _))

#print axioms prefix_rank

end LeanProofs.IPRA.Analysis.GaussianRationalFullRowInverse
