import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalSelectors

/-! # Reading a rectangular map on both coordinate summands -/

set_option autoImplicit false
set_option maxHeartbeats 530000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations.FiniteSetExponential (pair_eta fst_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m l d A B : PTm n}

theorem horizontal_parts (hp : Γ ⊢[PRAAx] le one p)
    (hn : Γ ⊢[PRAAx] N ≐ l+d) (ha : Γ ⊢[PRAAx] lt A (size p m N)) :
    let L := rem A (size p m l)
    let R := quo A (size p m l)
    Γ ⊢[PRAAx] lt L (size p m l) ⋏ lt R (size p m d) ⋏ horizontal p m l L R ≐ A := by
  have a := Common.pos_of_one_le (zero_lt m l hp)
  have b := (congrAp2 powF hn (.eqRefl (pw p m))).eqTrans ((pw_add _ _ _).eqTrans (IPRA.mul_comm _ _))
  exact .andI (div_mod_at a).andE₂ (.andI (fst_lt a (lt_congr (.eqRefl _) b ha))
    ((IPRA.add_comm _ _).eqTrans (pair_eta a A).eqSymm))

theorem horizontal_eq (p m l : PTm n) {U V : PTm n}
    (a : Γ ⊢[PRAAx] A ≐ B) (b : Γ ⊢[PRAAx] U ≐ V) :
    Γ ⊢[PRAAx] horizontal p m l A U ≐ horizontal p m l B V :=
  congrAdd a (congrMul b (.eqRefl _))

theorem horizontal_zero (p m l : PTm n) : Γ ⊢[PRAAx] horizontal p m l zero zero ≐ zero :=
  (congrAdd (.eqRefl _) (IPRA.zero_mul _)).eqTrans (IPRA.zero_add _)

theorem horizontal_eta (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (ha : Γ ⊢[PRAAx] lt A (size p m N)) :
    Γ ⊢[PRAAx] horizontal p m l (mul p m N l A (vertical p l d l (unit p l) zero))
      (mul p m N d A (vertical p l d d zero (unit p d))) ≐ A := by
  have e := horizontal_parts (le_trans Common.one_le_two hp) hn ha
  have a := (mul_eq _ _ _ _ e.andE₂.andE₂.eqSymm (.eqRefl (vertical p l d l (unit p l) zero))).eqTrans
    (horizontal_first _ hp hn e.andE₁)
  have b := (mul_eq _ _ _ _ e.andE₂.andE₂.eqSymm (.eqRefl (vertical p l d d zero (unit p d)))).eqTrans
    (horizontal_last hp hn e.andE₁ e.andE₂.andE₁)
  exact (horizontal_eq _ _ _ a b).eqTrans e.andE₂.andE₂

theorem horizontal_ext (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (ha : Γ ⊢[PRAAx] lt A (size p m N)) (hb : Γ ⊢[PRAAx] lt B (size p m N))
    (a : Γ ⊢[PRAAx] mul p m N l A (vertical p l d l (unit p l) zero) ≐
      mul p m N l B (vertical p l d l (unit p l) zero))
    (b : Γ ⊢[PRAAx] mul p m N d A (vertical p l d d zero (unit p d)) ≐
      mul p m N d B (vertical p l d d zero (unit p d))) :
    Γ ⊢[PRAAx] A ≐ B :=
  (horizontal_eta hp hn ha).eqSymm.eqTrans ((horizontal_eq _ _ _ a b).eqTrans (horizontal_eta hp hn hb))

#print axioms horizontal_ext

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
