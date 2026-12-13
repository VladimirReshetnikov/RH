import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithDifferent
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithReciprocal

/-! Normalize the linear projection by the inverse of Ω − Ω̄.
Only the discriminant 9239 occurs in this denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 520000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra
open SpreadMatrixTrace (same chain flip pre post assoc)
variable {n : ℕ} {Γ : List (Fm PTm n)} {N X Y Z A B E F G H c : PTm n}
open SpreadCodedTraceFamily (omegaMat omegaBarMat omegaMat_sub_id omegaMat_canonical omegaMat_integer)
open GaussianRationalHorner (ofGaussian)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedPAdicIntegrality
open SpreadCodedTowerHenselSeed (matIntegral_of_integerCells qmul_naturalPoint_ofGaussian_oneCode)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
variable {p : PTm n}

def normalizer (W : PTm n) :=
  let N := two*W
  matScale (ofGaussian oneCode (num 9239)) (matSub (omegaBarMat W) (omegaMat W) N N) N N

theorem normalization (W : PTm n) :
    let N := two*W
    Γ ⊢[PRAAx] same (rightMap (matSub (omegaMat W) (omegaBarMat W) N N) (normalizer W) N N N)
      (matId N) N N := by
  let N := two*W
  let z := ofGaussian oneCode (num 9239 : PTm n)
  have v := qmul_naturalPoint_ofGaussian_oneCode
    (by ipra_le! : Γ ⊢[PRAAx] le one (num 9239 : PTm n))
  exact chain (rightMap_scale_right z _ _ N N N)
    (chain (matScale_congr (.eqRefl z) (difference_product W)) (chain (matScale_mul _ _ _ _ _)
      (chain (matScale_congr ((qmul_commutative _ _).eqTrans v) (same_refl _ _ _))
        (matScale_one _ _ _ (matId_canonical _)))))

theorem normalizer_action (W : PTm n) :
    Γ ⊢[PRAAx] intertwines (omegaMat W) (normalizer W) (omegaMat W) (two*W) := by
  have h : Γ ⊢[PRAAx] intertwines (omegaMat W) (omegaMat W) (omegaMat W) (two*W) :=
    sameBit_of_same (same_refl _ _ _)
  have hc := omegaMat_canonical (Γ := Γ) W
  have b := intertwine_same (flip (omegaMat_sub_id W)) (intertwine_sub (intertwine_id hc) h)
  exact intertwine_scale _ (intertwine_sub b h)

theorem normalizer_integral (W : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hl : Γ ⊢[PRAAx] lt (num 9239) p) :
    Γ ⊢[PRAAx] matIntegral p (normalizer W) (two*W) (two*W) := by
  have h := LeanProofs.IPRA.AnalyticNumberTheory.Euler.rem_small hp.andE₁ hl
  have d : Γ ⊢[PRAAx] neg (dvd p (num 9239)) :=
    .impI (lt_irrefl zero _ (le_congr (.eqRefl _) (h.wk.eqSymm.eqTrans Prf.hyp0)
      (by ipra_le!)))
  have t := matIntegral_of_integerCells hp (omegaMat_integer W)
  have b := matDivisible_of_same (flip (omegaMat_sub_id W))
    (matDivisible_matSub hp (matIntegral_matId _ _ hp) t)
  exact matDivisible_congr_exp (zero_add zero) (matDivisible_matScale hp
    (reciprocal_integral (by ipra_le!) hp d) (matDivisible_matSub hp b t))

#print axioms normalization
#print axioms normalizer_action
#print axioms normalizer_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith
