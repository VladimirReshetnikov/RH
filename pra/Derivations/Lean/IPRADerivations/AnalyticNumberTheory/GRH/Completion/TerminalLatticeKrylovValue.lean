import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovCommute

/-! At the first stage we only need to evaluate the numerator
polynomial on b. Its coefficients occur in descending order. -/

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

theorem initial_vector (F H m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] same (col (down (action F H m) m) m zero) (matrix H m one) m one := by
  unfold same row
  ipra_enter [hi,ht] with [hm] using [subst_col,subst_down,subst_action,
    RationalRowSpanGaussianEmbedding.subst_matrix]
  ipra_rw [only_zero _ ht] using [subst_cell]
  exact (col_at _ _ _ _ _ hi (le_refl one)).eqTrans ((down_at _ _ _ _ hi hm).eqTrans
    ((TerminalIndexedReadback.first_cell _ _ _ _ hi).eqTrans (matrix_lookup _ _ _ _ _ hi (le_refl one)).eqSymm))

def evaluate (U b H r m : PTm n) :=
  rightMap (reversed U b r m) (matrix H m one) r m one

def agrees (p d v U Z b c H r m : PTm n) :=
  near p (d+v) (matScale (qmul (factor p d) (embed c)) (evaluate U b H r m) r one)
    (matScale (factor p d) (rightMap Z b r r one) r one) r one

ipra_subst evaluate
ipra_subst agrees

theorem value_test (p d v X F H c U Z b r m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hu : Γ ⊢[PRAAx] matIntegral p U r r) (hb : Γ ⊢[PRAAx] matIntegral p b r one)
    (ha : Γ ⊢[PRAAx] matIntegral p (weighed p d X m) m m)
    (a : Γ ⊢[PRAAx] same (weighed p d X m)
      (matScale (qmul (factor p d) (embed c)) (action F H m) m m) m m)
    (e : Γ ⊢[PRAAx] relation p (d+v) F U b r m) (g : Γ ⊢[PRAAx] commutes p v U Z r)
    (h : Γ ⊢[PRAAx] agrees p d v U Z b c H r m) :
    Γ ⊢[PRAAx] near p v (rightMap (columns U b r m) (lift X m) r m m)
      (rightMap Z (columns U b r m) r r m) r m := by
  refine propagate _ _ _ _ _ _ _ _ _ _ _ _ hp hm hu hb ha a e g ?_
  have y := chain (scaled_col _ _ _ _ _ hm a)
    (matScale_congr (.eqRefl _) (initial_vector F H m hm))
  exact transport (chain (pre _ _ y) (rightMap_scale_right _ _ _ _ _ _))
    (rightMap_scale_left _ _ _ _ _ _) h

#print axioms initial_vector
#print axioms value_test

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
