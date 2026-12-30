import IPRADerivations.Foundations.CubicScaleReservesAndFeeReductions
import IPRADerivations.Foundations.MonusBounds

/-! # A cubic lower bound for a scaled denominator

At B ≥ 6, subtracting two from any d ≥ B³ leaves at least
32 B. The same margin holds after scaling by an arbitrary R. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open LeanProofs.IPRA.Foundations.CubicScaleReservesAndFeeReductions (cube_eq)
open LeanProofs.IPRA.Foundations.MonusBounds (le_monus_of_add_le)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B d R e : PTm n}

theorem cube_le_power (hb : Γ ⊢[PRAAx] le one B) (he : Γ ⊢[PRAAx] le (num 3) e) :
    Γ ⊢[PRAAx] le (B*B*B) (pw B e) :=
  le_congr (cube_eq B) (.eqRefl _) (pw_le_pw_exp hb he)

theorem margin_of_cube (hb : Γ ⊢[PRAAx] le (num 6) B) (hd : Γ ⊢[PRAAx] le (B*B*B) d) :
    Γ ⊢[PRAAx] le (num 32*B) (monus d two) := by
  apply le_monus_of_add_le
  ipra_le sl hd + (𝔞 B * (𝔞 B + 6) + 4) * sl hb + 22

theorem room_of_cube (R : PTm n) (hb : Γ ⊢[PRAAx] le (num 6) B)
    (hd : Γ ⊢[PRAAx] le (B*B*B) d) :
    Γ ⊢[PRAAx] le (two*(two*(two*(two*(two*(R*B)))))) (R * monus d two) := by
  ipra_le 𝔞 R * sl (margin_of_cube hb hd)

theorem positive_of_cube (hr : Γ ⊢[PRAAx] le one R) (hb : Γ ⊢[PRAAx] le (num 6) B)
    (hd : Γ ⊢[PRAAx] le (B*B*B) d) :
    Γ ⊢[PRAAx] le one (R * monus d two) := by
  refine Common.one_le_mul _ _ hr ?_
  ipra_le sl (margin_of_cube hb hd) + 32 * sl hb + 191

#print axioms cube_le_power
#print axioms margin_of_cube
#print axioms room_of_cube
#print axioms positive_of_cube

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
