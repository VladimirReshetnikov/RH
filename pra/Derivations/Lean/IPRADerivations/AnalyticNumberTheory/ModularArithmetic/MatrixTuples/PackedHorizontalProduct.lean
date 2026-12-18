import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalParts

/-! # Multiplication on the two column blocks of a rectangular matrix -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N m t l d L R A B : PTm n}

theorem horizontal_components (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt L (size p m l)) (hr : Γ ⊢[PRAAx] lt R (size p m d))
    (ha : Γ ⊢[PRAAx] lt A (size p m l)) (hb : Γ ⊢[PRAAx] lt B (size p m d))
    (e : Γ ⊢[PRAAx] horizontal p m l L R ≐ horizontal p m l A B) :
    Γ ⊢[PRAAx] (L ≐ A) ⋏ (R ≐ B) := by
  have hn : Γ ⊢[PRAAx] l+d ≐ l+d := .eqRefl _
  exact .andI ((horizontal_first _ hp hn hl).eqSymm.eqTrans
    ((mul_eq _ _ _ _ e (.eqRefl _)).eqTrans (horizontal_first _ hp hn ha)))
    ((horizontal_last hp hn hl hr).eqSymm.eqTrans
      ((mul_eq _ _ _ _ e (.eqRefl _)).eqTrans (horizontal_last hp hn ha hb)))

theorem mul_horizontal (t A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ l+d) (hl : Γ ⊢[PRAAx] lt L (size p m l))
    (hr : Γ ⊢[PRAAx] lt R (size p m d)) :
    Γ ⊢[PRAAx] mul p t m N A (horizontal p m l L R) ≐
      horizontal p t l (mul p t m l A L) (mul p t m d A R) := by
  have h := le_trans Common.one_le_two hp
  refine (horizontal_eta hp hn (mul_lt _ _ _ _ _ h)).eqSymm.eqTrans (horizontal_eq _ _ _ ?_ ?_)
  · exact (mul_assoc _ _ _ _ _ _ _ h).eqTrans (mul_eq _ _ _ _ (.eqRefl _) (horizontal_first _ hp hn hl))
  exact (mul_assoc _ _ _ _ _ _ _ h).eqTrans (mul_eq _ _ _ _ (.eqRefl _) (horizontal_last hp hn hl hr))

theorem triangular_lt (D X T : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ l+d) :
    Γ ⊢[PRAAx] lt (triangular p N l d D X T) (size p N N) :=
  horizontal_lt hn (vertical_lt _ _ _ hp hn) (vertical_lt _ _ _ hp hn)

theorem horizontal_triangular (D X T R : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ l+d) (hl : Γ ⊢[PRAAx] lt L (size p m l)) :
    Γ ⊢[PRAAx] mul p m N N (horizontal p m l L R) (triangular p N l d D X T) ≐
      horizontal p m l (mul p m l l L D) (add p m d (mul p m l d L X) (mul p m d d R T)) := by
  have h := le_trans Common.one_le_two hp
  refine (mul_horizontal _ _ hp hn (vertical_lt _ _ _ h hn) (vertical_lt _ _ _ h hn)).eqTrans ?_
  refine horizontal_eq _ _ _ ((mul_horizontal_vertical _ _ _ _ h hn hl).eqTrans ?_)
    (mul_horizontal_vertical _ _ _ _ h hn hl)
  exact (add_eq _ _ _ (.eqRefl _) (mul_zero _ _ _ _ h)).eqTrans (add_zero h (mul_lt _ _ _ _ _ h))

#print axioms horizontal_components
#print axioms horizontal_triangular

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
