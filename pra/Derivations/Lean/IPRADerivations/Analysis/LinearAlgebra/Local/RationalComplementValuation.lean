import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComplementPowers
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi

/-! # Determinant valuations from a complementary factor of p

If ST = pI and T is a multiple of S^r modulo p, the normalized
valuation of det S is at most 1/(r+1).
-/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalCyclicAction (power subst_power power_zero power_succ commutes commute_power)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalDivision (rationalEq_trans rationalEq_symm rationalEq_multiply_congr rationalEq_refl)
open RationalLocalInversion (determinant_scaleMat)
open RationalLocalModuleLength (pPow pPow_props pInvPow_props)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value value_power value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p S T A m r k : PTm n}

theorem determinant_cyclic_power (A m k : PTm n) :
    Γ ⊢[PRAAx] rationalEq (determinant (power A m k) m)
      (RationalScalarPowerGaussianEmbedding.power (determinant A m) k) := by
  ipra_binduct k using [subst_rationalEq,subst_determinant,subst_power,
    RationalScalarPowerGaussianEmbedding.subst_power]
  · ipra_rw [power_zero,RationalScalarPowerGaussianEmbedding.power_zero] using
      [subst_rationalEq,subst_determinant]
    exact determinant_identityMat _
  · ipra_step [ih] using [subst_rationalEq,subst_determinant,subst_power,
      RationalScalarPowerGaussianEmbedding.subst_power]
    ipra_rw [power_succ,RationalScalarPowerGaussianEmbedding.power_succ] using
      [subst_rationalEq,subst_determinant]
    exact rationalEq_trans (determinant_congr_matEq _ _ _ (commute_power _ (matEq_refl _ _ _)))
      (rationalEq_trans (determinant_matMul _ _ _) (rationalEq_multiply_congr ih (rationalEq_refl _)))

theorem determinant_power_floor (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant A m))
    (b : Γ ⊢[PRAAx] bound p (power A m k) m m (ZT.ofNat r)) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (m*r)) (ZT.ofNat k * value p (determinant A m)) := by
  have i := divide_integral hp b
  have pos := integral_nonnegative _ _ _ hp (integralMatrix_of_integralRect i)
  have v := value_power _ _ k hp nz
  have d := congr_value _ _ _ hp v.andE₁ (determinant_cyclic_power _ _ _)
  have w := pInvPow_props _ r hp
  have a := value_power _ _ m hp w.andE₁
  have c := value_multiply _ _ _ hp a.andE₁ d.andE₁
  have z := congr_value _ _ _ hp c.andE₁ (determinant_scaleMat _ _ _)
  ipra_zle zsl pos with -ZT.toZ_eq z.andE₂ - ZT.toZ_eq c.andE₂ - ZT.toZ_eq a.andE₂ -
    𝔞 m * ZT.toZ_eq w.andE₂ - ZT.toZ_eq d.andE₂ - ZT.toZ_eq v.andE₂

theorem prime_multiple_values (hp : Γ ⊢[PRAAx] prime p)
    (st : Γ ⊢[PRAAx] primeMultiple p S T m) :
    Γ ⊢[PRAAx] nonzero (determinant S m) ⋏ nonzero (determinant T m) ⋏
      ZT.eq (value p (determinant S m) + value p (determinant T m)) (ZT.ofNat m) := by
  have w := (pPow_props _ one hp).andE₂
  have h := RationalLocalJacobi.val_determinant_scaleMat_id _ _ m hp w.andE₁
  have e := congr_value _ _ _ hp h.andE₁ (rationalEq_trans (rationalEq_symm (determinant_matMul S T m))
    (determinant_congr_matEq _ _ _ st))
  have nz := (nonzero_multiply_iff _ _).andE₁.impE e.andE₁
  have v := value_multiply _ _ _ hp nz.andE₁ nz.andE₂
  refine .andI nz.andE₁ (.andI nz.andE₂ (ZT.derive ?_))
  rw [← ZT.toZ_eq v.andE₂, ZT.toZ_eq e.andE₂, ZT.toZ_eq h.andE₂, ZT.toZ_mul, ZT.toZ_eq w.andE₂]
  simp

theorem complement_valuation (hp : Γ ⊢[PRAAx] prime p)
    (s : Γ ⊢[PRAAx] integralRect p S m m) (t : Γ ⊢[PRAAx] integralRect p T m m)
    (a : Γ ⊢[PRAAx] integralRect p A m m) (c : Γ ⊢[PRAAx] commutes S T m)
    (st : Γ ⊢[PRAAx] primeMultiple p S T m)
    (f : Γ ⊢[PRAAx] sameMod p T (matMul (power S m r) A m m m) m m) :
    Γ ⊢[PRAAx] nonzero (determinant S m) ⋏
      zle (ZT.ofNat (succ r) * value p (determinant S m)) (ZT.ofNat m) := by
  have b := of_equal hp st (scaled_bound _ hp (integralRect_identityMat _ _ hp))
  have d := prime_multiple_values hp st
  have lo := determinant_power_floor hp d.andE₂.andE₁ (complement_powers hp s t a c b f)
  refine .andI d.andE₁ ?_
  ipra_zle zsl lo with -𝔞 (succ r) * ZT.toZ_eq d.andE₂.andE₂

#print axioms determinant_cyclic_power
#print axioms determinant_power_floor
#print axioms prime_multiple_values
#print axioms complement_valuation

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
