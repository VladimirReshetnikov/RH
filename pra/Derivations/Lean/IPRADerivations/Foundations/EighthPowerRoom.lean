import IPRADerivations.Core.OrderTactics

/-! # A quartic bound with room for a linear remainder

For r ≥ 4, the sixth power is at least sixteen times
the fourth power. This covers two copies of the squared product
and the amount removed by truncated subtraction. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.EighthPowerRoom

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem room (m r : PTm n) (hr : Γ ⊢[PRAAx] le (num 4) r) (hm : Γ ⊢[PRAAx] le m r) :
    Γ ⊢[PRAAx] le (two*m*r*(m*r)) (monus (pw r (num 8)) (quo (num 5*r+one) two)) := by
  have mr := le_congr (.eqRefl _) (Common.pw_two r).eqSymm (mul_le_mul_right r hm)
  have quartic : Γ ⊢[PRAAx] le (m*r*(m*r)) (pw r (num 4)) :=
    le_congr (.eqRefl _) ((pw_add r two two).eqSymm.eqTrans (congrAp2 powF (by ipra_ring) (.eqRefl r)))
      (Common.mul_le_mul mr mr)
  have linear : Γ ⊢[PRAAx] le r (pw r (num 4)) := le_base_pw (by ipra_le!)
  have sq : Γ ⊢[PRAAx] le (num 16) (pw r two) :=
    le_congr (pw_numeral 4 2) (.eqRefl _) (pw_le_pw two hr)
  have large : Γ ⊢[PRAAx] le (num 16 * pw r (num 4)) (pw r (num 8)) :=
    le_trans (le_congr (.eqRefl _) (pw_add r two (num 4)).eqSymm
      (mul_le_mul_right (pw r (num 4)) sq)) (pw_le_pw_exp (le_trans (by ipra_le!) hr) (by ipra_le!))
  have half : Γ ⊢[PRAAx] le (quo (num 5*r+one) two) (num 5*r+one) := Division.quo_le_self (.eqRefl two)
  have rest := Common.le_add_monus (Γ := Γ) (pw r (num 8)) (quo (num 5*r+one) two)
  ipra_le! with [quartic,linear,hr,large,half,rest]

#print axioms room

end LeanProofs.IPRA.Foundations.EighthPowerRoom
