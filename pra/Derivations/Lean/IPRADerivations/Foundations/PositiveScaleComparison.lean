import IPRADerivations.Foundations.NaturalMinimum

/-! # An inclusive comparison is unchanged by a common positive factor -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalMinimum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {a : PTm n}

theorem choose_scale (u v : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] choose (a*u) (a*v) ≐ choose u v := by
  unfold choose
  ipra_rcases eq_or_ne (monus u v) zero as h | h with [ha]
  · exact (eqb_of_eq (mul_le_mul_left a (show _ ⊢[PRAAx] le u v from h))).eqTrans (eqb_of_eq h).eqSymm
  · have ne : _ ⊢[PRAAx] neg (monus (a*u) (a*v) ≐ zero) :=
      .impI (.impE h.wk (Common.mul_cancel_le ha.wk Prf.hyp0))
    exact (eqb_of_ne ne).eqTrans (eqb_of_ne h).eqSymm

#print axioms choose_scale

end LeanProofs.IPRA.Foundations.NaturalMinimum
