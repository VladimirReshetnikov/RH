import IPRADerivations.Foundations.FiniteSetExponential

/-! # Reading the prefix and leading digit of a finite grid index -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.Grid

open_ipra
open LeanProofs.IPRA.Probability.ProductPower (dg dg_low)
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_eta fst_lt rem_of_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m i f c : PTm n}

theorem digit_prefix (hm : Γ ⊢[PRAAx] le one m) (hi : Γ ⊢[PRAAx] lt i f) :
    Γ ⊢[PRAAx] dg m i (rem c (pw m f)) ≐ dg m i c := by
  have split := pair_eta (Common.pos_of_one_le (pw_one_le hm f)) c
  exact ((congrAp2 remF (congrAp2 quoF split (.eqRefl _)) (.eqRefl _)).eqTrans
    (dg_low (Common.pos_of_one_le hm) hi)).eqSymm

theorem digit_head (hm : Γ ⊢[PRAAx] le one m) (hc : Γ ⊢[PRAAx] lt c (m*pw m f)) :
    Γ ⊢[PRAAx] dg m f c ≐ quo c (pw m f) :=
  rem_of_lt (Common.pos_of_one_le hm) (fst_lt (Common.pos_of_one_le (pw_one_le hm f)) hc)

#print axioms digit_prefix
#print axioms digit_head

end LeanProofs.IPRA.Foundations.Grid
