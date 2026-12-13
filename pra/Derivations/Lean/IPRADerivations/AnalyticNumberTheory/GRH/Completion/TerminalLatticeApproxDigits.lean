import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxReplace

/-! Only finite approximations to the cleared action and observation
are needed. A may be any representative of p^d X at precision d+v.
The observation B is used at precision v+1. -/

set_option autoImplicit false
set_option maxHeartbeats 360000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral integralMatrix integralRow subst_integralMatrix)
open RationalGaussianEmbedding (embed embed_congr embed_multiply subst_embed)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeValuation (ratio subst_ratio)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open SpreadCodedMatrixAlgebra (matScale matScale_at matAdd matAdd_congr matScale_congr
  subst_matScale subst_matAdd)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible_of_same matIntegral_rightMap
  matDivisible_at subst_matIntegral qIntegral qDivisible_congr)
open SpreadMatrixTrace (same flip chain pre post assoc subst_same)
open TerminalIndexedMatrix (lift subst_lift lift_product)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianRationalHorner (canonical_congr canonical_pair)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open SpreadCodedMatrixAlgebra (canonicalCells canonicalRow canonical_at subst_canonicalCells
  matSub matSub_at subst_matSub matSub_canonical matAdd_at same_refl rightMap_canonical)
open SpreadMatrixTrace (row subst_row)
open SpreadCodedPAdicIntegrality (matDivisible matDivisibleRow subst_matDivisible)
open SpreadCodedMatrixAlgebra (matScale_sub matSub_congr matScale_mul matScale_one
  matScale_canonical rightMap_scale_right rightMap_sub_right)
open SpreadCodedPAdicIntegrality (qDivisible sDivisible sDivisible_congr sDivisible_normalize
  matDivisible_congr_exp matDivisible_matScale matDivisible_matAdd matDivisible_rightMap)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cleared_action (p d v X A C Z r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] matIntegral p C r m)
    (ha : Γ ⊢[PRAAx] matDivisible p (d+v) (matSub (weighed p d X m) A m m) m m)
    (h : Γ ⊢[PRAAx] matDivisible p (d+v) (matSub (rightMap C A r m m)
      (matScale (factor p d) (rightMap Z C r r m) r m) r m) r m) :
    Γ ⊢[PRAAx] matDivisible p v (matSub (rightMap C (lift X m) r m m) (rightMap Z C r r m) r m) r m := by
  refine cancel_scaled p d v _ _ _ hp (matSub_canonical _ _ _ _) ?_
  have a := replace_input hp hc ha h
  refine matDivisible_of_same (chain (matScale_sub _ _ _ _ _) ?_) a
  exact matSub_congr (flip (rightMap_scale_right _ _ _ _ _ _)) (same_refl _ _ _)

theorem from_tables (p d v G X A B L C Z r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] matIntegral p C r m) (hl : Γ ⊢[PRAAx] matIntegral p L m r)
    (hz : Γ ⊢[PRAAx] matIntegral p Z r r)
    (ha : Γ ⊢[PRAAx] matDivisible p (d+v) (matSub (weighed p d X m) A m m) m m)
    (hb : Γ ⊢[PRAAx] matDivisible p (succ v) (matSub (lift G m) B m m) m m)
    (u : Γ ⊢[PRAAx] matDivisible p (d+v) (matSub (rightMap C A r m m)
      (matScale (factor p d) (rightMap Z C r r m) r m) r m) r m)
    (w : Γ ⊢[PRAAx] matDivisible p (succ v) (matSub B (rightMap L C m r m) m m) m m) :
    Γ ⊢[PRAAx] witness p v G X m :=
  supply _ _ _ _ L C Z r _ (.andI hc (.andI hl (.andI hz
    (.andI (cleared_action _ _ _ _ _ _ _ _ _ hp hc ha u) (via_table hp hb w)))))

#print axioms cleared_action
#print axioms from_tables

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
