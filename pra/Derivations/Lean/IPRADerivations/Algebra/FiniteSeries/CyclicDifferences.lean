import Mathlib.Data.Nat.PrimeFin
import IPRADerivations.Algebra.FiniteSeries.PowerDifferences
import IPRADerivations.Algebra.FiniteSeries.CyclicSelection
import IPRADerivations.Foundations.NumeralDivisors

/-! # Killing every nonprimitive power of a root of fixed order

Use one difference at step m/p for each distinct prime divisor p of m.
The coefficient modulus, extension, root and power index are variable. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open MonicCoefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis subst_basis)
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot subst_weightedRoot)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_mul num_le subst_num nonunit_prime_cases)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def cyclicSteps (m : ℕ) : List ℕ := m.primeFactorsList.dedup.map (m / ·)

def cyclicDifferences (q : PTm n) (m : ℕ) :=
  powerDifferences q (num m) (weightedRoot q one one) zero (basis q (num m) one) (cyclicSteps m) zero
omit [Coefficients] in
ipra_subst cyclicDifferences [subst_powerDifferences,subst_weightedRoot,subst_basis,subst_num]

theorem power_factor_period (q F R S Z h : PTm n) {m p : ℕ} (hp : p.Prime) (dp : p ∣ m)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z (num m) ≐ coeffUnit q F R S)
    (dh : Γ ⊢[PRAAx] dvd (num p) h) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffPower q F R S Z h) (num (m/p)) ≐ coeffUnit q F R S := by
  have split : Γ ⊢[PRAAx] h ≐ num p * quo h (num p) := by
    cases p with
    | zero => exact absurd hp Nat.not_prime_zero
    | succ p => exact eq_of_dvd dh
  have size : Γ ⊢[PRAAx] (num p : PTm n) * num (m/p) ≐ num m := by
    simpa only [Nat.mul_div_cancel' dp] using num_mul (Γ := Γ) p (m/p)
  have align : Γ ⊢[PRAAx] h * num (m/p) ≐ num m * quo h (num p) := by
    refine (congrMul split (.eqRefl _)).eqTrans (Prf.eqTrans ?_ (congrMul size (.eqRefl _)))
    ipra_ring
  refine (coeff_power_mul q F R S Z h _ hq hF hR).eqSymm.eqTrans ?_
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) align).eqTrans ?_
  refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (coeff_power_congr _ _ _ _ root (.eqRefl _)).eqTrans (coeff_unit_power _ _ _ _ _ hq hF hR)

theorem cyclic_differences_vanish [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients]
    (q F R S Z h : PTm n) {m : ℕ} (hm : 2 ≤ m)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z (num m) ≐ coeffUnit q F R S)
    (bad : Γ ⊢[PRAAx] neg (gcd h (num m) ≐ one)) :
    Γ ⊢[PRAAx] inst2 packedEvalBody (cyclicDifferences q m) (cyclicPoint q F R S Z (num m) h) ≐
      coeffZero q F := by
  have size := num_le (Γ := Γ) hm
  have hom := cyclic_hom q F R S Z (num m) h hq hF hR size root
  have negation := hom_nat_scale_at packedEvalBody q (num m) q F _ (pred q)
    (monic_eval_scales q F R S (coeffPower q F R S Z h) (num m) (le_trans Common.one_le_two hq))
  refine (map_power_differences _ _ _ _ _ _ _ _ _ _ _ _ _ hom negation
    (cyclic_generator _ _ _ _ _ _ _ hq hF hR size)).eqTrans ?_
  refine nonunit_prime_cases (by omega) bad (fun p hp dp => .impI ?_)
  have mem : m/p ∈ cyclicSteps m :=
    List.mem_map.mpr ⟨p, List.mem_dedup.mpr ((Nat.mem_primeFactorsList (by omega)).mpr ⟨hp,dp⟩), rfl⟩
  exact power_differences_zero _ _ _ _ _ _ _ hq.wk hF.wk hR.wk mem
    (power_factor_period _ _ _ _ _ _ hp dp hq.wk hF.wk hR.wk root.wk .hyp0)

#print axioms power_factor_period
#print axioms cyclic_differences_vanish

end LeanProofs.IPRA.Algebra.FiniteSeries
