import IPRADerivations.Algebra.FiniteSeries.RescalePower
import IPRADerivations.Algebra.FiniteSeries.RescaleComposition
import IPRADerivations.Algebra.FiniteSeries.RescaleIdentity
import IPRADerivations.Algebra.FiniteSeries.TwistIteration
import IPRADerivations.Algebra.FiniteSeries.ModulusPeriod

/-! # Compute a whole twist orbit by two ordinary powers

The j-th iterate of A ↦ A(zX)^s is A(z^j X)^(s^j). This description
also works for j = 0 when multiplication by the unit fixes A. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_twist_comp (q F R S d L z s w t A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A) :
    Γ ⊢[PRAAx] wordTwist q F R S d L z s (wordTwist q F R S d L w t A) ≐
      wordTwist q F R S d L (coeffMul q F R S w z) (t*s) A := by
  refine (jet_power_congr _ _ _ _ _ (word_rescale_power _ _ _ _ _ _ _ _ _ hq hF hR
    (word_rescale_support _ _ _ _ _ _ _ _ hA)) (.eqRefl _)).eqTrans ?_
  refine (jet_power_power _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
  exact jet_power_congr _ _ _ _ _ (word_rescale_comp _ _ _ _ _ _ _ _ _ hq hF hR) (.eqRefl _)

theorem word_twist_identity (q F R S d L A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A) :
    Γ ⊢[PRAAx] wordTwist q F R S d L (coeffUnit q F R S) one A ≐ A :=
  (jet_power_congr _ _ _ _ _ (word_rescale_identity _ _ _ _ _ _ _ hq hF hR fixed) (.eqRefl _)).eqTrans
    (jet_first_power _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF fixed)

theorem twist_orbit_power (q F R S d L z s A j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A) :
    Γ ⊢[PRAAx] twistOrbit q F R S d L z s A j ≐
      wordTwist q F R S d L (coeffPower q F R S z j) (pw s j) A := by
  ipra_induct j using [subst_twistOrbit,subst_wordTwist,subst_coeffPower,pw]
  · refine (twist_seed _ _ _ _ _ _ _ _ _).eqTrans ?_
    ipra_rw [coeff_power_zero,pw_zero] using [subst_wordTwist]
    exact (word_twist_identity _ _ _ _ _ _ _ hq hF hR fixed).eqSymm
  · ipra_step [ih] with [hq,hF,hR,hA] using [subst_twistOrbit,subst_wordTwist,
      subst_coeffPower,pw,subst_jetSupport,subst_wordLength]
    refine (twist_orbit_succ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
    refine (word_twist_congr _ _ _ _ _ _ _ _ ih).eqTrans ?_
    ipra_rw [coeff_power_succ,pw_succ] using [subst_wordTwist]
    exact word_twist_comp _ _ _ _ _ _ _ _ _ _ _ hq hF hR hA

#print axioms word_twist_comp
#print axioms word_twist_identity
#print axioms twist_orbit_power

end LeanProofs.IPRA.Algebra.FiniteSeries
