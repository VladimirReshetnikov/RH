import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisCompression

/-! Compression commutes with the column choice. Use the source
index of each pivot to move a column through the matrix product. -/

set_option autoImplicit false
set_option maxHeartbeats 460000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRankNullityCriterion (rank subst_rank)
open GaussianRationalRankRowBound (rank_le_rows)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianTranslatedNonconstant (recode recode_congr subst_recode)
open TerminalWeylCoefficientSplit (coefficientAgreement equalRow agreement_at subst_coefficientAgreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (A B X Z Q R v m s : PTm n)

theorem mapped_primary (i j : PTm n) (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j (rank A v m)) :
    Γ ⊢[PRAAx] cell (rightMap Q (lifted A B X Z R v m s) v R v) i j ≐
      cell (rightMap Q X v R m) i (position A B v m s j) := by
  refine (right_map_cell _ _ _ _ _ _ _ hi (lt_of_lt_of_le hj (rank_le_rows _ _ _))).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi (primary_column A B v m s j h hj)).eqSymm)
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h,hj] using
    [subst_rank,subst_transpose,subst_scalarData,subst_lifted,subst_position]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _)
    (lifted_primary _ _ _ _ _ _ _ _ _ _ h hk hj)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem mapped_secondary (i j : PTm n) (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hi : Γ ⊢[PRAAx] lt i v) (lo : Γ ⊢[PRAAx] le (rank A v m) j) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] cell (rightMap Q (lifted A B X Z R v m s) v R v) i j ≐
      cell (rightMap Q Z v R s) i (secondary A B v m s j) := by
  have b := secondary_column A B v m s j h lo hj
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans
    (Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi b.andE₂).eqSymm)
  unfold scalarDot
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hk] with [h,lo,hj] using
    [subst_rank,subst_transpose,subst_scalarData,subst_lifted,subst_secondary]
  exact (scalar_body_at _ _ _ _ _).eqTrans ((qmul_congr (.eqRefl _)
    (lifted_secondary _ _ _ _ _ _ _ _ _ _ h hk lo hj)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

#print axioms mapped_primary
#print axioms mapped_secondary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
