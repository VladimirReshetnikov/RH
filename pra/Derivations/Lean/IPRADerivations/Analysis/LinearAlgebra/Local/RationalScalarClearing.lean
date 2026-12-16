import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct

/-! # Clearing a rational matrix with a common natural denominator -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open GaussianRationalSyntheticBounds (natCode)
open RationalMatrixAlgebra
open RationalPrimeValuation (value nonzero value_multiply value_power congr_value)
open RationalPrimeValuationOrder (value_one not_dvd_one_of_prime)
open RationalFactorialIntegral (value_natCode)
open RationalDeterminantPrimeIntegral (integral_normalize)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalLocalInversion (scaleMat scaleMat_congr_matEq scaleMat_mul_left integralRect_scaleMat
  determinant_scaleMat)
open RationalDivision (rationalEq_refl)
open PolynomialBisection (zle_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scalar_value (p d k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) :
    let D := scaleMat (natCode d) (identityMat k) k k
    Γ ⊢[PRAAx] nonzero (determinant D k) ⋏
      ZT.eq (value p (determinant D k)) (ZT.ofNat (k * val p d)) := by
  intro D
  have num := value_natCode p d hp hd
  have exp := value_power p _ k hp num.andE₁
  have oneVal := value_one p hp
  have unit := congr_value p _ _ hp oneVal.andE₁ (determinant_identityMat k)
  have mul := value_multiply p _ _ hp exp.andE₁ unit.andE₁
  have det := congr_value p _ _ hp mul.andE₁ (determinant_scaleMat _ _ k)
  refine .andI det.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq det.andE₂,ZT.toZ_eq mul.andE₂,ZT.toZ_add,ZT.toZ_eq unit.andE₂,
    ZT.toZ_eq oneVal.andE₂,ZT.toZ_eq exp.andE₂,ZT.toZ_mul,ZT.toZ_eq num.andE₂]
  simp only [ZT.toZ_ofNat,Q.mk_zero,Q.mk_mul,map_mul,map_zero,_root_.add_zero]

theorem cost_of_scaled (p A m k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (int : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode d) A m k) m k) :
    Γ ⊢[PRAAx] le (clearCost p A m k) (k * val p d) := by
  let D := scaleMat (natCode d) (identityMat k) k k
  have num := integral_normalize p one (ZT.ofNat d) hp (le_refl _) (not_dvd_one_of_prime hp)
  have ok := integralRect_scaleMat p _ _ k k hp num (integralRect_identityMat p k hp)
  have clear := integralRect_congr_matEq p _ _ m k hp (wellFormedRect_matMul A D m k k)
    (matEq_trans (scaleMat_mul_left _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right A m k))) int
  have det := scalar_value p d k hp hd
  have opt := colClearMat_optimal p A D m k hp ok det.andE₁ clear
  exact le_congr (add_zero _) (add_zero _) (zle_congr rfl (ZT.toZ_eq det.andE₂) opt)

#print axioms cost_of_scaled

end LeanProofs.IPRA.Analysis.RationalLocalClearing
