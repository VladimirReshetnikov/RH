import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovValue

/-! Finite local data for a charged multiplication matrix. Neither a
splitting field nor a full matrix of congruences on the multiplication
algorithm is an input. The local rank may depend on the prime. -/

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

def charge (c F H m : PTm n) := dilate c (multiplicationMatrix F H m) m

def certificate (p v T c F H m U Z a b r : PTm n) :=
  let d := digits p (charge c F H m) m
  matIntegral p U r r ⋏ matIntegral p Z r r ⋏ matIntegral p a one r ⋏ matIntegral p b r one ⋏
    matchesTrace p (succ v) U a b r T m ⋏ commutes p v U Z r ⋏
    relation p (d+v) F U b r m ⋏ agrees p d v U Z b c H r m

ipra_subst charge
ipra_subst certificate

theorem realize (p v T c F H m U Z a b r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hh : Γ ⊢[PRAAx] rowShape H m zero)
    (h : Γ ⊢[PRAAx] certificate p v T c F H m U Z a b r) :
    Γ ⊢[PRAAx] witness p v (hankel T m) (charge c F H m) m := by
  unfold certificate at h
  ipra_rcases h as ⟨hu,hz,ha,hb,ht,hg,he,hv⟩
  have hc := columns_integral p U b r m hp hu hb
  have hl := rows_integral p U a r m hp hu ha
  have eq := value_test p _ v (charge c F H m) F H c U Z b r m hp hm hu hb
    (initial _ _ _ hp) (cleared_stages _ _ _ _ _ _ hm hf hh) he hg hv
  exact supply _ _ _ _ _ _ _ _ _ (.andI hc (.andI hl (.andI hz
    (.andI eq (recovery _ _ _ _ _ _ _ _ ht)))))

#print axioms realize

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
