import IPRADerivations.Algebra.FiniteSeries.LogPower
import IPRADerivations.Algebra.FiniteSeries.TwistComposition
import IPRADerivations.Algebra.FiniteSeries.TwistSum
import IPRADerivations.Algebra.FiniteSeries.TwistCycle

/-! # The linear twist acts on the logarithmic derivative -/

set_option autoImplicit false
set_option maxHeartbeats 1950000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem twist_sum_succ (q F R S d L z s U m : PTm n) :
    Γ ⊢[PRAAx] twistSum q F R S d L z s U (succ m) ≐
      jetAdd q F (wordLength d L) (twistSum q F R S d L z s U m) (linearTwist q F R S d L z s U m) :=
  (jet_sum_succ _ _ _ _ _ _).eqTrans
    (jet_add_congr _ _ _ (.eqRefl _) (linear_twist_body_at _ _ _ _ _ _ _ _ _ _))

variable [ModularCoefficients]

theorem log_euler_orbit (q F R S d L z s A U i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) A)
    (hU : Γ ⊢[PRAAx] jetSupport wordMask (pairT d L) q F (wordLength d L) U)
    (fixed : Γ ⊢[PRAAx] jetMul q F R S (wordLength d L) A (jetUnit q F R S (wordLength d L)) ≐ A)
    (row : Γ ⊢[PRAAx] logEuler q F R S d L A U) :
    Γ ⊢[PRAAx] logEuler q F R S d L (twistOrbit q F R S d L z s A i)
      (linearTwist q F R S d L z s U i) := by
  ipra_rw [twist_orbit_power _ _ _ _ _ _ _ _ _ _ hq hF hR hA fixed] using [subst_logEuler]
  exact log_euler_power q F R S d L _ _ (pw s i) hq hF hR
    (word_rescale_support q F R S d L (coeffPower q F R S z i) A hA)
    (log_euler_rescale q F R S d L (coeffPower q F R S z i) A U hq hF hR hA hU row)

#print axioms twist_sum_succ
#print axioms log_euler_orbit

end LeanProofs.IPRA.Algebra.FiniteSeries
