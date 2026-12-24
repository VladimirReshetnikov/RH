import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder
import IPRADerivations.Geometry.HypercubeSplit
import IPRADerivations.Core.OrderTactics

/-! # A binary length bound on the loss from geometric damping

For D positive, the cost of damping the term p^D by the ratio
mD/(mD+1) once per binary digit is bounded by the digit cost of p
after multiplication by m. All inequalities have denominators cleared. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra
open LeanProofs.IPRA.Geometry.HypercubeSplit (bernoulli)
open GaussianRootSchedule (binaryLength)
open GaussianRootScheduleOrder (binary_length_le_of_le_pow binary_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D j d : PTm n}

/-- Bernoulli's inequality for the loss at a single exponent. -/
theorem power_loss (a j : PTm n) :
    Γ ⊢[PRAAx] le (succ a * monus (pw (succ a) j) (pw a j)) (j * pw (succ a) j) := by
  have h := le_congr ((pw_succ _ _).eqTrans (mul_comm _ _))
    (congrAdd (mul_comm _ _) (.eqRefl _)) (bernoulli (Γ := Γ) a j)
  exact le_congr (Common.monus_scale _ _ _) (.eqRefl _) (Order.monus_le_of_le_add h)

/-- Any exponent bounded by dD incurs at most d units of scaled loss. -/
theorem scaled (m : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hj : Γ ⊢[PRAAx] le j (d * D)) :
    let v := pw (succ (m * D)) j
    let u := pw (m * D) j
    Γ ⊢[PRAAx] le (m * monus v u) (v * d) := by
  intro v u
  apply Common.mul_cancel_le hD
  ipra_le [v,u] 𝔞 (monus v u) + sl (power_loss (Γ := Γ) (m * D) j) + 𝔞 v * sl hj

theorem binary_loss (p m : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    let β := binaryLength (pw p D)
    let v := pw (succ (m * D)) β
    let u := pw (m * D) β
    Γ ⊢[PRAAx] le (m * monus v u) (v * binaryLength p) :=
  scaled m hD (binary_length_le_of_le_pow _ _ (binary_power p D))

#print axioms power_loss
#print axioms scaled
#print axioms binary_loss

end LeanProofs.IPRA.Analysis.BinaryDamping
