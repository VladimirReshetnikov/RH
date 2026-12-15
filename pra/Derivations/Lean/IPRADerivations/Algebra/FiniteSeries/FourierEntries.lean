import IPRADerivations.Algebra.FiniteSeries.FourierFrame
import IPRADerivations.Algebra.FiniteSeries.RootPowers
import IPRADerivations.Algebra.FiniteAlgebra.RationalLinear

/-! # Fourier entries in the power basis

Row h and column u use the exponent Kᵤ h modulo m. In the cyclic
algebra this gives a rational vector with a single nonzero slot
when the common multiplier is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Algebra.FiniteAlgebra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Analysis.GaussianRationalSyntheticBounds (natCode subst_natCode)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (scalarVector)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRowMultiplicity (digitRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fourierExponent (m K h u : PTm n) := rem (entry K u * h) m
ipra_subst fourierExponent [rem,subst_entry]

def rationalFourierEntry (m K a h u : PTm n) :=
  rationalScale m (natCode a) (rationalBasis m (fourierExponent m K h u))
ipra_subst rationalFourierEntry [subst_rationalScale,subst_natCode,subst_rationalBasis,subst_fourierExponent]

theorem cleared_fourier_entry (p k m K a h u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k)) :
    let q := pw p k
    Γ ⊢[PRAAx] clearedTable p k one m (rationalFourierEntry m K a h u)
      (scalarVector q m a (digitRows q m (pw q (fourierExponent m K h u)))) :=
  cleared_natural_scale _ _ _ _ _ _ _ hp (cleared_basis _ _ _ _ _ hp hq)

theorem fourier_entry_power [Coefficients] (q F R S t m Z K a h u : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (root : Γ ⊢[PRAAx] coeffPower q F R S Z m ≐ coeffUnit q F R S)
    (hh : Γ ⊢[PRAAx] lt h m) (hu : Γ ⊢[PRAAx] lt u t) :
    Γ ⊢[PRAAx] entry (entry (fourierTable q F R S t m Z K a) h) u ≐
      coeffScale q F a (coeffPower q F R S Z (fourierExponent m K h u)) := by
  refine (character_entry _ _ _ _ _ _ _ _ _ _ hh hu).eqTrans ?_
  refine (coeff_scalar_left _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans ?_
  refine scalar_right_congr _ _ _ ((coeff_power_unit _ _ _ _ _ _ hq hF hR).eqTrans ?_)
  refine (coeff_power_congr _ _ _ _ (point_table_at _ _ _ _ _ _ _ _ hu) (.eqRefl _)).eqTrans ?_
  exact (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans (root_power_rem _ _ _ _ _ _ _ root)

#print axioms cleared_fourier_entry
#print axioms fourier_entry_power

end LeanProofs.IPRA.Algebra.FiniteSeries
