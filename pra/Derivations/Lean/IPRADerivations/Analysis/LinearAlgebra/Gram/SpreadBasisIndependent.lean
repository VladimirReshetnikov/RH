import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadBasisMap

/-! The lifted columns are independent as soon as their projections
give the two target families and the second target family spans. -/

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

theorem agree_self (Y R v : PTm n) : Γ ⊢[PRAAx] coefficientAgreement Y Y R v := by
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] using [subst_recode,subst_cell]
  exact .eqRefl _

variable (A B X Z Q R v m s : PTm n)

theorem compressed_at (i j : PTm n) (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hx : Γ ⊢[PRAAx] coefficientAgreement A (rightMap Q X v R m) v m)
    (hz : Γ ⊢[PRAAx] coefficientAgreement B (rightMap Q Z v R s) v s)
    (hi : Γ ⊢[PRAAx] lt i v) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] recode (cell (frame A B v m s) i j) ≐
      recode (cell (rightMap Q (lifted A B X Z R v m s) v R v) i j) := by
  ipra_cases (lt_or_le j (rank A v m)) as [early,late] with [h,hx,hz,hi,hj]
  · have pos := primary_column A B v m s j h early
    exact (recode_congr (primary_at _ _ _ _ _ _ _ h hi early)).eqTrans
      ((agreement_at _ _ _ _ _ _ hx hi pos).eqTrans
        (recode_congr (mapped_primary A B X Z Q R v m s i j h hi early)).eqSymm)
  · have pos := secondary_column A B v m s j h late hj
    exact (recode_congr (secondary_at _ _ _ _ _ _ _ h hi late hj)).eqTrans
      ((agreement_at _ _ _ _ _ _ hz hi pos.andE₂).eqTrans
        (recode_congr (mapped_secondary A B X Z Q R v m s i j h hi late hj)).eqSymm)

theorem lifted_rank (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hx : Γ ⊢[PRAAx] coefficientAgreement A (rightMap Q X v R m) v m)
    (hz : Γ ⊢[PRAAx] coefficientAgreement B (rightMap Q Z v R s) v s) :
    Γ ⊢[PRAAx] rank (lifted A B X Z R v m s) R v ≐ v := by
  refine rank_of_compression _ Q _ _ _ (lifted_shape _ _ _ _ _ _ _ _ h) (frame_basis A B v m s h) ?_
  unfold coefficientAgreement equalRow
  ipra_enter [hi,hj] with [h,hx,hz] using [subst_rank,subst_transpose,subst_coefficientAgreement,
    subst_rightMap,subst_recode,subst_cell,subst_frame,subst_lifted]
  exact compressed_at _ _ _ _ _ _ _ _ _ _ _ h hx hz hi hj

theorem lifted_rank_of_readings (Y : PTm n) (sy : Γ ⊢[PRAAx] shape Y R v)
    (h : Γ ⊢[PRAAx] rank (transpose B v s) s v ≐ v)
    (hx : Γ ⊢[PRAAx] coefficientAgreement A (rightMap Q X v R m) v m)
    (hz : Γ ⊢[PRAAx] coefficientAgreement B (rightMap Q Z v R s) v s)
    (hy : Γ ⊢[PRAAx] coefficientAgreement Y (lifted A B X Z R v m s) R v) :
    Γ ⊢[PRAAx] rank Y R v ≐ v :=
  (matching_rank _ _ _ _ sy (lifted_shape _ _ _ _ _ _ _ _ h) hy).eqTrans
    (lifted_rank A B X Z Q R v m s h hx hz)

#print axioms agree_self
#print axioms compressed_at
#print axioms lifted_rank
#print axioms lifted_rank_of_readings

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
