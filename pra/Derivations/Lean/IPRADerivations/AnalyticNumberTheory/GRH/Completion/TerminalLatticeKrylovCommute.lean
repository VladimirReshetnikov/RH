import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovRelation

/-! A commutator at the original precision suffices. Multiplying the
local action by the clearing factor supplies the extra digits. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open GaussianRationalMatrixFiniteSums (scalarBody scalarData scalar_body_at subst_scalarData)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr qadd_congr)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (qsub subst_qsub)
open SpreadCodedMatrixAlgebra (matSub matSub_at subst_matSub)
open SpreadCodedMatrixAlgebra (matSub_congr same_refl rightMap_sub_left rightMap_sub_right)
open SpreadCodedPAdicIntegrality (matDivisible_of_same matDivisible_congr_exp matDivisible_rightMap)
open TerminalLatticeApprox (via_table)
open SpreadCodedPAdicIntegrality (subst_qDivisible)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement stage)
open GaussianMonicCompanionAction (scalarCompanion column column_lookup
  multiplication_stage_succ multiplication_matrix_cell)
open GaussianPolynomialMonicCompanion (values monicValues)
open RationalBivariateGaussianEmbedding (embedded_row_shape)
open RationalGaussianEmbedding (embed scalarZero)
open RationalRowSpanGaussianEmbedding (matrix)
open TerminalIndexedAction (action subst_action)
open SpreadCodedMatrixAlgebra (matScale matScale_at subst_matScale matScale_congr
  matScale_mul rightMap_scale_right rightMap_scale_left)
open RationalGaussianEmbedding (embed_congr embed_multiply subst_embed)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexSplit (dilate dilate_entry subst_dilate)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLatticeApprox (factor weighed subst_factor subst_weighed)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalMonicScalarNorm (multiplicationMatrix)
open TerminalLatticeApprox (cancel_scaled factor_divisible witness supply initial)
open SpreadCodedMatrixAlgebra (matScale_sub matSub_canonical)
open SpreadCodedPAdicIntegrality (matDivisible_matScale)
open TerminalTraceRecovery (hankel)
open TerminalIndexedDenominator (digits)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def commutes (p v U Z r : PTm n) :=
  near p v (rightMap U Z r r r) (rightMap Z U r r r) r r

ipra_subst commutes

theorem raise_precision (p d v U Z r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] commutes p v U Z r) :
    Γ ⊢[PRAAx] commutes p (d+v) U (matScale (factor p d) Z r r) r := by
  have a := matDivisible_matScale hp (factor_divisible p d hp) h
  refine matDivisible_of_same ?_ a
  refine chain ?_ (flip (matScale_sub _ _ _ _ _))
  exact matSub_congr (rightMap_scale_right _ _ _ _ _ _) (rightMap_scale_left _ _ _ _ _ _)

theorem lower_precision (p d v X C Z r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] near p (d+v) (rightMap (back C r m) (down (weighed p d X m) m) r m m)
      (rightMap (matScale (factor p d) Z r r) C r r m) r m) :
    Γ ⊢[PRAAx] near p v (rightMap C (lift X m) r m m) (rightMap Z C r r m) r m := by
  refine cancel_scaled p d v _ _ _ hp (matSub_canonical _ _ _ _) ?_
  refine matDivisible_of_same (chain (matScale_sub _ _ _ _ _) ?_) h
  exact matSub_congr (chain (flip (rightMap_scale_right _ _ _ _ _ _)) (reverse_product _ _ _ _))
    (flip (rightMap_scale_left _ _ _ _ _ _))

theorem propagate (p d v X F H c U Z b r m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hu : Γ ⊢[PRAAx] matIntegral p U r r) (hb : Γ ⊢[PRAAx] matIntegral p b r one)
    (ha : Γ ⊢[PRAAx] matIntegral p (weighed p d X m) m m)
    (a : Γ ⊢[PRAAx] same (weighed p d X m) (matScale c (action F H m) m m) m m)
    (e : Γ ⊢[PRAAx] relation p (d+v) F U b r m) (g : Γ ⊢[PRAAx] commutes p v U Z r)
    (h : Γ ⊢[PRAAx] near p (d+v)
      (rightMap (reversed U b r m) (col (down (weighed p d X m) m) m zero) r m one)
      (rightMap (matScale (factor p d) Z r r) b r r one) r one) :
    Γ ⊢[PRAAx] near p v (rightMap (columns U b r m) (lift X m) r m m)
      (rightMap Z (columns U b r m) r r m) r m :=
  lower_precision _ d _ _ _ _ _ _ hp (all_columns _ _ _ _ _ _ _ _ _ _ hp hu hb
    (down_integral _ _ _ ha) (scaled_stages _ _ _ _ _ a) (intertwine _ _ _ _ _ _ _ hp hm e)
    (raise_precision _ _ _ _ _ _ hp g) h)

#print axioms raise_precision
#print axioms lower_precision
#print axioms propagate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
