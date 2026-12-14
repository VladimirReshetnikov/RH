import IPRADerivations.Algebra.FiniteSeries.WordIndex
import IPRADerivations.Core.InductTactics

/-! # Testing addition of two exponent words at a fixed total degree

When the degrees already agree, both sides have the same block
offset. The equality test can discard that offset without assumptions
on the individual words. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem eqb_offset (c e f : PTm n) :
    Γ ⊢[PRAAx] eqb (c+e) (c+f) ≐ eqb e f := by
  ipra_cases (eq_or_ne e f) as [same,diff]
  · exact (eqb_of_eq (congrAdd (.eqRefl c) same)).eqTrans (eqb_of_eq same).eqSymm
  · exact (eqb_of_ne (.impI (diff.wk.impE (add_left_cancel .hyp0)))).eqTrans (eqb_of_ne diff).eqSymm

theorem word_index_indicator (d U e f j k l m : PTm n) (hd : Γ ⊢[PRAAx] k+l ≐ m) :
    Γ ⊢[PRAAx] eqb (wordIndex d U e k + wordIndex d U f l) (wordIndex d U j m) ≐
      eqb (e+f) j := by
  have step := (word_index_add (Γ := Γ) d U e f k l).eqTrans
    (congrAdd (congrMul (.eqRefl (wordBlock d U)) hd) (.eqRefl (e+f)))
  exact (Common.congrEqb step (.eqRefl _)).eqTrans (eqb_offset _ _ _)

#print axioms word_index_indicator

end LeanProofs.IPRA.Algebra.FiniteSeries
