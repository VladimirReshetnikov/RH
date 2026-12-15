import IPRADerivations.Algebra.FiniteSeries.CyclicConstant
import IPRADerivations.Algebra.FiniteSeries.CyclicGridSelection

/-! # Recover all Fourier entries at any fixed period, including composite periods

The period may be supplied by an arithmetic expression with a proof
of its value. All other inputs, including the precision, remain free. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_eq_of_entries)
open MonicCoefficients
open LeanProofs.IPRA.Foundations.GcdSubstitution (subst_gcd)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le subst_num)

variable [Coefficients] [ModularCoefficients] [CoordinateCoefficients] [MonicCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cyclic_differences_selector (q F R S Z m : PTm n) {M : ℕ} (size : 2 ≤ M)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] m ≐ num M)
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] cyclicSelector q F R S Z m (cyclicDifferences q M) := by
  ipra_rw [hm] at root using [subst_coeffPower]
  ipra_rw [hm] using [subst_cyclicSelector]
  refine .andI (cyclic_differences_one _ size hq) ?_
  ipra_enter [_hh,bad] with [hq,hF,hR,root] using
    [subst_num,subst_cyclicDifferences,subst_coeffUnit,subst_coeffPower,subst_coeffZero,
     subst_cyclicPoint,subst_inst2,subst_gcd,pw]
  exact cyclic_differences_vanish _ _ _ _ _ _ size hq hF hR root bad

theorem cyclic_grid_differences [UnitReduction] (f : PTm 2) (q F R S Z d L t m K a w y u i : PTm n)
    {M : ℕ} (size : 2 ≤ M)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] m ≐ num M) (hL : Γ ⊢[PRAAx] le L (t*w))
    (hz : Γ ⊢[PRAAx] separatedPowers q F R S Z m)
    (inv : Γ ⊢[PRAAx] rem (m*u) q ≐ one) (hi : Γ ⊢[PRAAx] lt i (wordLength d L)) :
    Γ ⊢[PRAAx] entry (fourierGrid f q F R S Z d L t m K a w y) i ≐
      coeffScale q F (cyclicRead q m (entry (cyclicGrid f q d L t m K a w y) i) (cyclicDifferences q M))
        (coeffUnit q F R S) :=
  cyclic_grid_selection _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR
    (le_congr (.eqRefl _) hm.eqSymm (num_le size)) hL hz inv
    (cyclic_differences_selector _ _ _ _ _ _ size hq hF hR hm hz.andE₁) hi

#print axioms cyclic_differences_selector
#print axioms cyclic_grid_differences

end LeanProofs.IPRA.Algebra.FiniteSeries
