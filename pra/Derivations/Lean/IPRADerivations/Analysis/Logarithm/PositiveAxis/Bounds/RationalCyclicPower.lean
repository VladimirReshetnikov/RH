import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalCyclicLogarithm
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalPrescribedRate

/-! # A logarithmic bound for cyclic differences of a power

Each cyclic difference multiplies the squared norm cap by four.
Use log 4 ≤ 2 on the same denominator as the given base price. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalLogarithmRate

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalSyntheticBounds (natCode)
open RationalCyclicAction (bound)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B D : PTm n} {a : ZT n}

theorem under_cyclic_power (k f : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (base : Γ ⊢[PRAAx] under B one D a) :
    let q := bound (natCode (pw B k)) f
    Γ ⊢[PRAAx] under (zabs (numeratorOf q)) (denominatorOf q) D
      (ZT.ofNat k*a + ZT.ofNat (two*f*D)) := by
  have p : Γ ⊢[PRAAx] under (pw B k) one D (ZT.ofNat k*a) :=
    under_congr hd (.eqRefl _) (pw_base_one k) (.eqRefl D) (ZT.derive rfl) (power k hd base)
  have c : Γ ⊢[PRAAx] under (pw (two+two) f) one D (ZT.ofNat (two*f*D)) :=
    under_scaled (le_refl one) hd (under_four_power f) (by ipra_zle 0)
  exact under_multiply hd (under_normalize p) (under_normalize c)

#print axioms under_cyclic_power

end LeanProofs.IPRA.Analysis.RationalLogarithmRate
