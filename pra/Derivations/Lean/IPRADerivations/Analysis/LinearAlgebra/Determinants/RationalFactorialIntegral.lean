import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalPrimeSumFloor
import IPRADerivations.Combinatorics.KummerDigits

/-! # Clearing a factorial denominator at a single prime

The input rational need not be reduced. The products used in the
integrality tests are normalized, including when the input is zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalFactorialIntegral

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime fact_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_congr val_one)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_ofNat)
open LeanProofs.IPRA.Combinatorics.KummerDigits (legendre_sum)
open Products (fact)
open RationalPrimeValuation (nonzero value value_of_representation value_multiply val_prime_power)
open RationalArithmetic (multiply multiply_guard)
open RationalDeterminantPrimeIntegral (integral denominator_valuation_zero)
open RationalPrimeIntegralSum (integral_of_nonnegative)
open GaussianRationalSyntheticBounds (natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem value_natCode (p a : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] nonzero (natCode a) ⋏ ZT.eq (value p (natCode a)) (ZT.ofNat (val p a)) := by
  have h := value_of_representation p _ _ _ hp
    (le_congr (.eqRefl _) (zabs_ofNat a).eqSymm ha) (le_refl one) (natCode_represents a)
  have e : Γ ⊢[PRAAx] ZT.eq (⟨val p (zabs (ZT.ofNat a)), val p one⟩ : ZT n) (ZT.ofNat (val p a)) :=
    (congrAdd (val_congr p (zabs_ofNat a)) (.eqRefl zero)).eqTrans
      (congrAdd (.eqRefl _) (val_one hp.andE₁).eqSymm)
  exact .andI h.andE₁ (ZT.derive ((ZT.toZ_eq h.andE₂).trans (ZT.toZ_eq e)))

/-- A positive clearing factor may be replaced by any natural number
of at least the same valuation at the given prime. -/
theorem change_factor (p a b x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (cost : Γ ⊢[PRAAx] le (val p a) (val p b))
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode a) x)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode b) x) := by
  apply integral_of_nonnegative _ _ hp (multiply_guard _ _)
  ipra_enter [nz] with [hp,ha,hb,cost,hi]
  have hx := (RationalPrimeFactors.factors _ _ nz).andE₂
  have u := value_natCode p a hp ha
  have v := value_natCode p b hp hb
  have s := value_multiply p _ x hp u.andE₁ hx
  have t := value_multiply p _ x hp v.andE₁ hx
  have d := denominator_valuation_zero p _ hp hi
  have z : _ ⊢[PRAAx] zle (ZT.ofNat zero) (value p (multiply (natCode a) x)) :=
    le_congr ((zero_add _).eqTrans d).eqSymm (.eqRefl _) (zero_le _)
  ipra_zle zsl z + sl cost with
    ZT.toZ_eq t.andE₂ + ZT.toZ_eq v.andE₂ - ZT.toZ_eq s.andE₂ - ZT.toZ_eq u.andE₂

theorem factorial_bound (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] le (val p (fact d)) d := by
  have h := mul_le_mul_right (val p (fact d)) (Common.one_le_monus_of_lt _ _ hp.andE₁)
  exact le_trans (le_congr (one_mul _) (.eqRefl _) h)
    (le_congr (.eqRefl _) (legendre_sum hp d) (le_add_left _ _))

theorem factorial_clear (p d k x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le (val p (fact d)) k)
    (hi : Γ ⊢[PRAAx] integral p (multiply (natCode (fact d)) x)) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p k)) x) :=
  change_factor p _ _ x hp (Common.one_le_of_pos (fact_pos d))
    (Common.one_le_of_pos (Common.pos_pw (Common.pos_of_two_le hp.andE₁) k))
    (le_congr (.eqRefl _) (val_prime_power p k hp).eqSymm hk) hi

#print axioms value_natCode
#print axioms change_factor
#print axioms factorial_bound
#print axioms factorial_clear

end LeanProofs.IPRA.Analysis.RationalFactorialIntegral
