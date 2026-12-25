import IPRADerivations.Algebra.FiniteSeries.ScalarPowerReading
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPowerEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalAffineResidue
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.GaussianResidueAgreement
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ValuationTransfer

/-! # A power row acting on a column of integer representatives

A congruence of the natural power sum determines the entire one-by-one
product modulo the prime. No reduced-code assumption on the column is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 165000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries (scalarTerms scalar_terms_at)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborIntegralResidue (holds subst_holds)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianResidueDot (readsColumn holds_scalar_dot)
open RationalGaussianEmbedding (embed subst_embed)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub_at subst_matSub)
open RationalMatrixValuation (modAt bound boundRow)
open RationalMonicAction (natural_scalar_holds)
open RationalPrimeDivisibility (agreesAt agrees_one_of_holds atLeast_subtract_of_scaled_agreement
  agree_integral_factor nat_integral)
open RationalPrimeSumFloor (subst_atLeast floor_of_equal)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix matrix_lookup)
open RationalSignedInteger (natCode subst_natCode)
open RationalDivision (subst_subtract subtract_congr rationalEq_of_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m A k w y u : PTm n} {r : PTm 2}

theorem scalar_identity_modAt (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k (cell A zero zero) (natCode u)) :
    Γ ⊢[PRAAx] modAt p k A (scaleMat (natCode u) (identityMat one) one one) one one := by
  have test := atLeast_subtract_of_scaled_agreement (k := ZT.ofNat k) hp
    (agree_integral_factor hp (nat_integral p (pw p zero) hp) h)
  unfold modAt bound boundRow
  ipra_enter [hi,hj] with [hp,test] using [AnalyticNumberTheory.Fermat.subst_prime,subst_matSub,subst_scaleMat,subst_natCode,
    subst_identityMat,subst_cell,subst_atLeast,subst_subtract,ZT.subst_ofNat]
  refine floor_of_equal _ _ _ _ hp (rationalEq_of_eq ?_) test
  refine (matSub_at _ _ _ _ _ _ hi hj).eqTrans (subtract_congr ?_ (scalar_identity_cell _ hi hj))
  exact cell_congr (.eqRefl _) (Order.eq_zero_of_lt_one hi) (Order.eq_zero_of_lt_one hj)

private theorem power_term (w i : PTm n) :
    Γ ⊢[PRAAx] inst2 (pw (var 1) (var 0)) i w ≐ pw w i := by
  ipra_eval [pw,subst_ap2]

theorem evaluation_holds (w : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (col : Γ ⊢[PRAAx] readsColumn r p m (matrix A m one) zero y) :
    Γ ⊢[PRAAx] holds (embed (cell (matMul (evaluationRow w m) A one m one) zero zero))
      p (ap2 (sumF (scalarTerms r)) m (pairT w y)) := by
  ipra_rw [matMul_cell_embedding _ _ _ _ _ _ _ (le_refl one) (le_refl one)] using [subst_holds]
  refine holds_scalar_dot (pw (var 1) (var 0)) r (scalarTerms r) _ _ m zero zero p
    w y (pairT w y) hp ?_ col ?_
  · ipra_enter [hi] with [hp] using [subst_matrix,subst_evaluationRow]
    ipra_rw [matrix_lookup _ _ _ _ _ (le_refl one) hi,
      evaluationRow_at _ (le_refl one) hi,power_term] using [subst_holds,subst_embed]
    exact natural_scalar_holds _ hp
  · ipra_enter [_hi] using [subst_pairT]
    exact (scalar_terms_at _ _ _ _).eqTrans (congrMul (.eqRefl _) (power_term _ _).eqSymm)

theorem evaluation_modAt (hp : Γ ⊢[PRAAx] prime p)
    (col : Γ ⊢[PRAAx] readsColumn r p m (matrix A m one) zero y)
    (eq : Γ ⊢[PRAAx] rem (ap2 (sumF (scalarTerms r)) m (pairT w y)) p ≐ rem u p) :
    Γ ⊢[PRAAx] modAt p one (matMul (evaluationRow w m) A one m one)
      (scaleMat (natCode u) (identityMat one) one one) one one := by
  have read := evaluation_holds w (le_trans Common.one_le_two hp.andE₁) col
  exact scalar_identity_modAt hp
    (agrees_one_of_holds hp (.andI read.andE₁ (read.andE₂.eqTrans eq)))

#print axioms scalar_identity_modAt
#print axioms evaluation_holds
#print axioms evaluation_modAt

end LeanProofs.IPRA.Analysis.RationalMetricGraph
