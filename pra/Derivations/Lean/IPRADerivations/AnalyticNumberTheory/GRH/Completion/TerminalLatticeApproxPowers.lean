import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxRecovery

/-! If C X = Z C + E G and G = L C + B(pG), the observed
powers are integral for all exponents. There is no precision loss
as the exponent increases. -/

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
open TerminalIndexedCompanion (unit subst_unit)
open TerminalIndexedLattice (walk subst_walk)
open TerminalLatticeDescent (horizon subst_guard subst_run subst_limit)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def action (G X C Z E r m : PTm n) :=
  same (rightMap C (lift X m) r m m)
    (matAdd (rightMap Z C r r m) (rightMap E (lift G m) r m m) r m) r m
ipra_subst action [subst_same,subst_rightMap,subst_lift,subst_matAdd]

theorem step (p G X C Z E W r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hz : Γ ⊢[PRAAx] matIntegral p Z r r) (he : Γ ⊢[PRAAx] matIntegral p E r m)
    (h : Γ ⊢[PRAAx] action G X C Z E r m)
    (a : Γ ⊢[PRAAx] observed p C W r m)
    (b : Γ ⊢[PRAAx] matIntegral p (lift (product G W m) m) m m) :
    Γ ⊢[PRAAx] observed p C (product X W m) r m := by
  have u := pre C r (show Γ ⊢[PRAAx] same (lift (product X W m) m)
    (rightMap (lift X m) (lift W m) m m m) m m from lift_product _ _ _)
  have v := chain u (flip (assoc C (lift X m) (lift W m) r m m m))
  have d := chain (chain v (post (lift W m) m h)) (rightMap_add_left _ _ _ _ _ _)
  have y := chain (assoc (Γ := Γ) E (lift G m) (lift W m) r m m m)
    (pre E r (flip (show Γ ⊢[PRAAx] same (lift (product G W m) m)
      (rightMap (lift G m) (lift W m) m m m) m m from lift_product _ _ _)))
  have f := chain d (matAdd_congr (assoc Z C (lift W m) r r m m) y)
  exact matDivisible_of_same f (matDivisible_matAdd hp (matIntegral_rightMap hp hz a)
    (matIntegral_rightMap hp he b))

theorem powers (p G X L C Z E B r m j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] matIntegral p C r m) (hl : Γ ⊢[PRAAx] matIntegral p L m r)
    (hz : Γ ⊢[PRAAx] matIntegral p Z r r) (he : Γ ⊢[PRAAx] matIntegral p E r m)
    (hb : Γ ⊢[PRAAx] matIntegral p B m m)
    (h : Γ ⊢[PRAAx] action G X C Z E r m) (t : Γ ⊢[PRAAx] recovery p G L C B r m) :
    Γ ⊢[PRAAx] observed p C (walk X (unit m) m j) r m := by
  ipra_binduct_upto j using [subst_observed,subst_walk]
  · ipra_rw [TerminalIndexedLattice.start] using [subst_observed]
    exact unit_observed _ _ _ _ hp hc
  · ipra_step [ih,_hj] with [hp,hl,hz,he,hb,h,t] using [Fermat.subst_prime,
      subst_observed,subst_walk,subst_matIntegral,subst_action,subst_recovery]
    ipra_rw [TerminalIndexedLattice.advance] using [subst_observed]
    exact step _ _ _ _ _ _ _ _ _ hp hz he h ih (recover _ _ _ _ _ _ _ _ hp hl hb t ih)

#print axioms step
#print axioms powers

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
