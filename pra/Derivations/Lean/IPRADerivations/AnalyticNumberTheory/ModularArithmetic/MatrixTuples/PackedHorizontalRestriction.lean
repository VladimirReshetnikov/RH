import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalIntertwining

/-! # Restricting a block diagonal intertwining equation to its two summands -/

set_option autoImplicit false
set_option maxHeartbeats 610000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t l d N k T B C M V : PTm n}

theorem diagonal_first (B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ l+d) (hc : Γ ⊢[PRAAx] lt C (size p l l)) :
    Γ ⊢[PRAAx] mul p N N l (diagonal p N l d C B) (vertical p l d l (unit p l) zero) ≐
      mul p N l l (vertical p l d l (unit p l) zero) C := by
  have h := le_trans Common.one_le_two hp
  exact (diagonal_mul _ _ _ _ _ h hn).eqTrans
    ((vertical_eq _ _ _ _ ((mul_unit hp hc).eqTrans (unit_mul hp hc).eqSymm)
      ((mul_zero _ _ _ _ h).eqTrans (zero_mul_matrix _ _ _ _ h).eqSymm)).eqTrans
        (vertical_mul_right _ _ _ _ _ h hn).eqSymm)

theorem diagonal_last (C : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ l+d) (hb : Γ ⊢[PRAAx] lt B (size p d d)) :
    Γ ⊢[PRAAx] mul p N N d (diagonal p N l d C B) (vertical p l d d zero (unit p d)) ≐
      mul p N d d (vertical p l d d zero (unit p d)) B := by
  have h := le_trans Common.one_le_two hp
  exact (diagonal_mul _ _ _ _ _ h hn).eqTrans
    ((vertical_eq _ _ _ _ ((mul_zero _ _ _ _ h).eqTrans (zero_mul_matrix _ _ _ _ h).eqSymm)
      ((mul_unit hp hb).eqTrans (unit_mul hp hb).eqSymm)).eqTrans
        (vertical_mul_right _ _ _ _ _ h hn).eqSymm)

theorem restrict_horizontal (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (hc : Γ ⊢[PRAAx] lt C (size p l l)) (hb : Γ ⊢[PRAAx] lt B (size p d d))
    (e : Γ ⊢[PRAAx] mul p t t N T (horizontal p t l M V) ≐
      mul p t N N (horizontal p t l M V) (diagonal p N l d C B)) :
    Γ ⊢[PRAAx] (mul p t t l T M ≐ mul p t l l M C) ⋏ (mul p t t d T V ≐ mul p t d d V B) := by
  have h := le_trans Common.one_le_two hp
  have a := horizontal_first V hp hn hm
  have b := horizontal_last hp hn hm hv
  exact .andI ((mul_eq _ _ _ _ (.eqRefl _) a.eqSymm).eqTrans
    ((intertwines_comp h e (diagonal_first B hp hn hc)).eqTrans (mul_eq _ _ _ _ a (.eqRefl _))))
    ((mul_eq _ _ _ _ (.eqRefl _) b.eqSymm).eqTrans
      ((intertwines_comp h e (diagonal_last C hp hn hb)).eqTrans (mul_eq _ _ _ _ b (.eqRefl _))))

theorem restrict_append (hp : Γ ⊢[PRAAx] le two p) (hd : Γ ⊢[PRAAx] le one d)
    (hm : Γ ⊢[PRAAx] lt M (size p t (d*k))) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (hb : Γ ⊢[PRAAx] lt B (size p d d))
    (e : Γ ⊢[PRAAx] mul p t t (d*succ k) T (horizontal p t (d*k) M V) ≐
      mul p t (d*succ k) (d*succ k) (horizontal p t (d*k) M V) (copies p d (succ k) B)) :
    Γ ⊢[PRAAx] (mul p t t (d*k) T M ≐ mul p t (d*k) (d*k) M (copies p d k B)) ⋏
      (mul p t t d T V ≐ mul p t d d V B) := by
  have h := le_trans Common.one_le_two hp
  exact restrict_horizontal hp (mul_succ _ _) hm hv (copies_lt _ _ _ h) hb
    (e.eqTrans (mul_eq _ _ _ _ (.eqRefl _) (copies_append _ _ h hd)))

#print axioms restrict_append

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
