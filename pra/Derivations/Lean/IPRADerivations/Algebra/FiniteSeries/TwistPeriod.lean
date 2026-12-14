import IPRADerivations.Algebra.FiniteSeries.TwistComposition
import IPRADerivations.Algebra.FiniteSeries.PowerPeriod
import IPRADerivations.Algebra.FiniteSeries.WordPeriod

/-! # Return to the seed under arithmetic order conditions

The coefficient and exponent are tested in different rings. The
exponent must act as one modulo a power period of the entire jet. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_orbit_of_period (q F R S d L z s A m b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A)
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z m ≐ coeffUnit q F R S)
    (period : Γ ⊢[PRAAx] jetPower q F R S (wordLength d L) A b ≐ jetUnit q F R S (wordLength d L))
    (hs : Γ ⊢[PRAAx] rem (pw s m) b ≐ one) :
    Γ ⊢[PRAAx] twistOrbit q F R S d L z s A m ≐ A := by
  refine (twist_orbit_power _ _ _ _ _ _ _ _ _ _ hq hF hR hA fixed).eqTrans ?_
  refine (jet_power_congr _ _ _ _ _ ((word_rescale_congr _ _ _ _ _ _ hz (.eqRefl _)).eqTrans
    (word_rescale_identity _ _ _ _ _ _ _ hq hF hR fixed)) (.eqRefl _)).eqTrans ?_
  exact jet_power_of_rem_one _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF fixed period hs

variable [ModularCoefficients]

theorem twist_orbit_period (q F R S d L z s A m t : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A)
    (init : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S)
    (cut : Γ ⊢[PRAAx] lt d (pw two t))
    (hz : Γ ⊢[PRAAx] coeffPower q F R S z m ≐ coeffUnit q F R S)
    (hs : Γ ⊢[PRAAx] rem (pw s m) (pw q t) ≐ one) :
    Γ ⊢[PRAAx] twistOrbit q F R S d L z s A m ≐ A :=
  twist_orbit_of_period _ _ _ _ _ _ _ _ _ _ _ hq hF hR hA fixed hz
    (word_modulus_period _ _ _ _ _ _ _ _ hq hF hR hA fixed init cut) hs

#print axioms twist_orbit_of_period
#print axioms twist_orbit_period

end LeanProofs.IPRA.Algebra.FiniteSeries
