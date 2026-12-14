import IPRADerivations.Algebra.DividedPowers.ConstantPowerTest
import IPRADerivations.Algebra.DividedPowers.EighthLift
import IPRADerivations.Foundations.NumeralPrimes
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerInverse

/-! # Roots in a quadratic extension of the parameter algebra

Take γ² = X − 1. At seven, X¹² = −7 gives the common fourth root
T = X³ and lifts γ to a fourth root of unity, then to an eighth
root. At three the relation 2X⁸ = −3 gives a fourth root of unity
by the same construction. The vanishing powers used in the lifts
are computed at the original precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse prime_power_inverse odd_power)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_self')
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem imaginary_of_parameter_power (γ X p D U j k : PTm n)
    (hq : c.q = pw p k)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (hγ : constantTable c γ ^ 2 = constantTable c X - 1)
    (root : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X D ≐ coeffScale c.q c.F p U) :
    constantTable c (imaginaryLift c.q c.F c.R c.S γ X j (D*k)) ^ 2 = -1 := by
  refine imaginary_lift c γ X j _ odd inv ?_ hγ
  have h := c.hq
  have hr := c.hR
  rw [hq] at h hr root ⊢
  exact coeff_parameter_nilpotent _ _ _ _ _ _ _ _ h c.hF hr root

omit [Coefficients] [ModularCoefficients] in
private theorem lift_parameters (p : ℕ) (k : PTm n)
    (hq : c.q = pw (num p) k) (hk : Γ ⊢[PRAAx] le one k)
    (hp : Γ ⊢[PRAAx] prime (num p : PTm n))
    (odd : Γ ⊢[PRAAx] rem (num p : PTm n) two ≐ one)
    (pos : 1 ≤ p) (nd : 32 % p ≠ 0) :
    (Γ ⊢[PRAAx] rem c.q two ≐ one) ∧
    (Γ ⊢[PRAAx] rem (primePowerInverse (num p) k (num 32) * num 32) c.q ≐ one) := by
  rw [hq]
  exact ⟨odd_power _ _ odd,prime_power_inverse _ _ _ hp hk
    (.impI (not_dvd_num 32 p pos nd (.eqRefl _) .hyp0))⟩

theorem seven_extension_roots (γ X k : PTm n)
    (hq : c.q = pw (num 7) k) (hk : Γ ⊢[PRAAx] le one k) (hn : Γ ⊢[PRAAx] le one c.N)
    (hγ : constantTable c γ ^ 2 = constantTable c X - 1)
    (hx : constantTable c X ^ 12 = -7) :
    let P := coeffPower c.q c.F c.R c.S
    let T := P X (num 3)
    let ρ := P T two
    let j := primePowerInverse (num 7) k (num 32)
    let i := imaginaryLift c.q c.F c.R c.S γ X j (num 12*k)
    let η := eighthLift c.q c.F c.R c.S i j k
    (Γ ⊢[PRAAx] P ρ two ≐ coeffScale c.q c.F (num 7)
      (coeffScale c.q c.F (pred c.q) (coeffUnit c.q c.F c.R c.S))) ∧
    constantTable c η ^ 4 = -1 ∧ constantTable c i ^ 2 = -1 ∧
    constantTable c η ^ 2 = constantTable c i := by
  intro P T ρ j i η
  obtain ⟨odd,inv⟩ := lift_parameters c 7 k hq hk
    (prime_num 7 2 (by decide) (by decide) (by decide))
    (div_mod_unique (z := succ (succ (succ (succ (succ two))))) (q := succ two)
      (r := one) (K' := one) (by ipra_ring) (le_refl two)).andE₂ (by decide) (by decide)
  have root := constant_power_negative c X 12 7 hn (by simpa using hx)
  have hi : constantTable c i ^ 2 = -1 :=
    imaginary_of_parameter_power c γ X _ _ _ j k hq odd inv hγ root
  have div : Γ ⊢[PRAAx] dvd c.q (pw (num 7) k) := by
    rw [← hq]
    exact dvd_self' (Common.pos_of_one_le (table_modulus_pos c))
  obtain ⟨square,fourth⟩ := eighth_lift c i j k inv div hi
  refine ⟨constant_power_negative c ρ 2 7 hn ?_,fourth,hi,square⟩
  unfold ρ T P
  rw [constant_table_power_two,constant_table_power_num,← _root_.pow_mul,← _root_.pow_mul]
  simpa using hx

theorem three_extension_roots (γ X k : PTm n)
    (hq : c.q = pw (num 3) k) (hk : Γ ⊢[PRAAx] le one k) (hn : Γ ⊢[PRAAx] le one c.N)
    (hγ : constantTable c γ ^ 2 = constantTable c X - 1)
    (hx : 2 * constantTable c X ^ 8 = -3) :
    let j := primePowerInverse (num 3) k (num 32)
    let i := imaginaryLift c.q c.F c.R c.S γ X j (num 8*k)
    constantTable c i ^ 2 = -1 := by
  intro j i
  obtain ⟨odd,inv⟩ := lift_parameters c 3 k hq hk
    (prime_num 3 1 (by decide) (by decide) (by decide))
    (div_mod_unique (z := succ two) (q := one) (r := one) (K' := one)
      (by ipra_ring) (le_refl two)).andE₂ (by decide) (by decide)
  have root := constant_power_negative_half c X 8 3 hn odd (by simpa using hx)
  exact imaginary_of_parameter_power c γ X _ _ _ j k hq odd inv hγ root

#print axioms imaginary_of_parameter_power
#print axioms seven_extension_roots
#print axioms three_extension_roots

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
