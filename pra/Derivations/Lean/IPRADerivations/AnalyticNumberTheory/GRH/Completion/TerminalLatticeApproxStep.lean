import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeApproxIntegral

/-! For Y = A + B(pY), integrality of p^(k+1)Y implies that
of p^k Y whenever A and B are integral. The dimensions are internal. -/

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

theorem scale {p k A r m : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] matIntegral p A r m) :
    Γ ⊢[PRAAx] matIntegral p (matScale (factor p k) A r m) r m :=
  matDivisible_congr_exp (zero_add zero) (matDivisible_matScale hp (factor_integral p k hp) h)

private theorem paired (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] qmul (factor p k) (factor p one) ≐ factor p (succ k) := by
  refine (embed_multiply _ _).eqSymm.eqTrans (embed_congr ((TerminalIndexedRatio.add _ _ _ _ _ hp).eqTrans ?_))
  ipra_rw [zero_add zero,show Γ ⊢[PRAAx] k+one ≐ succ k by ipra_ring]

def equation (p A B Y m : PTm n) :=
  same (lift Y m) (matAdd A (rightMap B (weighed p one Y m) m m m) m m) m m
ipra_subst equation [subst_same,subst_matAdd,subst_rightMap,subst_weighed,subst_lift]

theorem decrease (p A B Y m k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] matIntegral p A m m) (hb : Γ ⊢[PRAAx] matIntegral p B m m)
    (e : Γ ⊢[PRAAx] equation p A B Y m)
    (h : Γ ⊢[PRAAx] matIntegral p (weighed p (succ k) Y m) m m) :
    Γ ⊢[PRAAx] matIntegral p (weighed p k Y m) m m := by
  let t := factor p k
  have a := chain (matScale_congr (.eqRefl t) e) (matScale_add _ _ _ _ _)
  have b := chain (matScale_mul (Γ := Γ) t (factor p one) (lift Y m) m m)
    (matScale_congr (paired p k hp) (same_refl _ _ _))
  have c := chain (flip (rightMap_scale_right t B (weighed p one Y m) m m m)) (pre B m b)
  have s := chain a (matAdd_congr (same_refl _ _ _) c)
  exact matDivisible_of_same s (matDivisible_matAdd hp (scale hp ha) (matIntegral_rightMap hp hb h))

#print axioms scale
#print axioms decrease

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeApprox
