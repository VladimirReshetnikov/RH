import IPRADerivations.Algebra.FiniteSeries.CyclicShiftSupport
import IPRADerivations.Algebra.FiniteSeries.PrimeDifferenceMap
import IPRADerivations.Algebra.FiniteSeries.PrimeDifferenceZero
import IPRADerivations.Algebra.FiniteSeries.CyclicGridSelection
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.CommonPrime

/-! # Select the primitive orbit at an internal cyclic period

When h is not a unit modulo m, take the least prime divisor of
gcd(h,m). The corresponding factor vanishes at Z^h. Together with
the constant term calculation this produces a selector without any
external factorization of m. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open MonicCoefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (common_prime)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem prime_factor_period (q F R S Z h m p : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S)
    (hp : Γ ⊢[PRAAx] prime p) (dh : Γ ⊢[PRAAx] dvd p h) (dm : Γ ⊢[PRAAx] dvd p m) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffPower q F R S Z h) (quo m p) ≐ coeffUnit q F R S := by
  have pp := prime_eq_succ_pred hp
  have align : Γ ⊢[PRAAx] h * quo m p ≐ m * quo h p := by
    refine (congrMul (eq_of_dvd' pp dh) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (congrMul (eq_of_dvd' pp dm) (.eqRefl _)).eqSymm)
    ipra_ring
  refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) align).eqTrans ?_
  refine (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact (coeff_power_congr _ _ _ _ root (.eqRefl _)).eqTrans (coeff_unit_power _ _ _ _ _ hq hF hR)

variable [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] [UnitReduction]

theorem cyclic_prime_vanish (q F R S Z h m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m)
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S)
    (bad : Γ ⊢[PRAAx] neg (gcd h m ≐ one)) :
    Γ ⊢[PRAAx] inst2 packedEvalBody (cyclicPrimeProduct q m m) (cyclicPoint q F R S Z m h) ≐
      coeffZero q F := by
  have hom := cyclic_hom q F R S Z m h hq hF hR hm root
  have negate := hom_nat_scale_at packedEvalBody q m q F _ (pred q)
    (monic_eval_scales q F R S (coeffPower q F R S Z h) m (le_trans Common.one_le_two hq))
  refine (map_prime_differences _ _ _ _ _ _ _ _ _ _ _ _ _ hom negate
    (cyclic_generator _ _ _ _ _ _ _ hq hF hR hm)).eqTrans ?_
  ipra_rcases (common_prime h m (le_trans Common.one_le_two hm) bad) as ⟨hp,dh,dm,small⟩
  exact prime_differences_vanish _ _ _ _ _ _ _ hq hF hR hp dm small
    (prime_factor_period _ _ _ _ _ _ _ _ hq hF hR root hp dh dm)

theorem cyclic_prime_selector (q F R S Z m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m)
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] cyclicSelector q F R S Z m (cyclicPrimeProduct q m m) := by
  refine .andI (cyclic_prime_support _ _ _ hq hm).andE₁ ?_
  ipra_enter [_hh,bad] with [hq,hF,hR,hm,root] using
    [subst_cyclicPrimeProduct,subst_coeffUnit,subst_coeffPower,subst_coeffZero,
     subst_cyclicPoint,subst_inst2,subst_gcd,pw]
  exact cyclic_prime_vanish _ _ _ _ _ _ _ hq hF hR hm root bad

theorem cyclic_grid_prime_product (f : PTm 2) (q F R S Z d L t m K a w y u i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le two m) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (inv : Γ ⊢[PRAAx] rem (m*u) q ≐ one) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (fourierGrid f q F R S Z d L t m K a w y) i ≐
      coeffScale q F (cyclicRead q m (entry (cyclicGrid f q d L t m K a w y) i) (cyclicPrimeProduct q m m))
        (coeffUnit q F R S) :=
  cyclic_grid_selection _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR
    hm hL hz inv
    (cyclic_prime_selector _ _ _ _ _ _ hq hF hR hm hz.andE₁) hi

#print axioms prime_factor_period
#print axioms cyclic_prime_vanish
#print axioms cyclic_prime_selector
#print axioms cyclic_grid_prime_product

end LeanProofs.IPRA.Algebra.FiniteSeries
