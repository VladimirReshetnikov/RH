import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmRate
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.PowerTactics

/-! # Changing a factor in a rational logarithmic estimate

If `C/D = (A/B) (X/Y)^k` and the correction has only been bounded
after raising it to a power `p`, keep that power in the estimate.
The identity also certifies positivity of the new denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B C D X Y T : PTm n} {a b : ZT n}

theorem under_ratio_power (p k : PTm n) (ht : Γ ⊢[PRAAx] le one T)
    (hc : Γ ⊢[PRAAx] le one C) (base : Γ ⊢[PRAAx] under A B T a)
    (step : Γ ⊢[PRAAx] under (pw X p) (pw Y p) T b)
    (eq : Γ ⊢[PRAAx] C*(B*pw Y k) ≐ D*(A*pw X k)) :
    Γ ⊢[PRAAx] under (pw C p) (pw D p) T (ZT.ofNat p*a+ZT.ofNat k*b) := by
  have whole := product ht (power p ht base) (power k ht step)
  have cross : Γ ⊢[PRAAx] pw C p*(pw B p*pw (pw Y p) k) ≐ pw D p*(pw A p*pw (pw X p) k) := by
    refine Prf.eqTrans ?_ ((congrAp2 powF (.eqRefl p) eq).eqTrans ?_) <;> ipra_pow_eq
  have hc' := pw_one_le hc p
  have hd := OrderTactics.one_le_of_mul_left
    (le_congr (.eqRefl _) cross (Common.one_le_mul _ _ hc' whole.andE₁.andE₂))
  exact under_mono (.andI hc' hd) whole (le_congr (.eqRefl _) cross (le_refl _))

#print axioms under_ratio_power

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
