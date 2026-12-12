import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxStep

/-! Remove the denominator by bounded induction, starting at the
sum of the coded denominator valuations. No inverse of I − pB is needed. -/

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
open SpreadCodedMatrixAlgebra (same_refl matScale_mul matScale_add matScale_one rightMap_scale_right
  rightMap_scale_left rightMap_add_left canonicalCells)
open SpreadCodedPAdicIntegrality (matDivisible_congr_exp matDivisible_matScale matDivisible_matAdd)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem induction_down (p A B Y m d j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matIntegral p A m m) (hb : Γ ⊢[PRAAx] matIntegral p B m m)
    (e : Γ ⊢[PRAAx] equation p A B Y m)
    (h : Γ ⊢[PRAAx] matIntegral p (weighed p d Y m) m m)
    (le' : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] matIntegral p (weighed p (monus d j) Y m) m m := by
  ipra_binduct_upto j using [subst_matIntegral,subst_weighed]
  · ipra_rw [monus_zero] using [subst_matIntegral,subst_weighed]
    exact h
  · ipra_step [ih,hi] with [hp,ha,hb,e,le'] using [Fermat.subst_prime,
      subst_equation,subst_matIntegral,subst_weighed]
    ipra_rw [Common.monus_succ_of_lt (le_trans hi le')] at ih using [subst_matIntegral,subst_weighed]
    exact decrease _ _ _ _ _ _ hp ha hb e ih

private theorem unity (p Y m : PTm n) :
    Γ ⊢[PRAAx] same (weighed p zero Y m) (lift Y m) m m := by
  have h : Γ ⊢[PRAAx] canonicalCells (lift Y m) m m := by
    unfold canonicalCells SpreadCodedMatrixAlgebra.canonicalRow
    ipra_enter [hi,hj] using [subst_lift]
    exact GaussianRationalHorner.canonical_congr (matrix_lookup _ _ _ _ _ hi hj)
      (RationalGaussianEmbedding.embed_canonical _)
  have t := (embed_congr (TerminalLocalDirections.ratio_one (Γ := Γ) p)).eqTrans
    RationalGaussianEmbedding.embed_one
  exact chain (matScale_congr t (same_refl _ _ _)) (matScale_one _ _ _ h)

theorem contraction (p A B Y m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matIntegral p A m m) (hb : Γ ⊢[PRAAx] matIntegral p B m m)
    (e : Γ ⊢[PRAAx] equation p A B Y m) :
    Γ ⊢[PRAAx] matIntegral p (lift Y m) m m := by
  have t := induction_down p A B Y m _ _ hp ha hb e (initial p Y m hp) (le_refl _)
  ipra_rw [monus_self] at t using [subst_matIntegral,subst_weighed]
  exact matDivisible_of_same (flip (unity _ _ _)) t

#print axioms contraction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
