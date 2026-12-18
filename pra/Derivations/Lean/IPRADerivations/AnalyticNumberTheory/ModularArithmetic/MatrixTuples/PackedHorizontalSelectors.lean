import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHorizontalInverse
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameRetraction
import IPRADerivations.Foundations.MixedRadixExpansion

/-! # Extracting the two components of a left inverse of [M V] -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N t l d k M V W X Y : PTm n}

theorem horizontal_lt (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (hv : Γ ⊢[PRAAx] lt V (size p t d)) :
    Γ ⊢[PRAAx] lt (horizontal p t l M V) (size p t N) :=
  lt_congr (.eqRefl _) ((congrAp2 powF hn (.eqRefl _)).eqTrans (pw_add _ _ _)).eqSymm
    (Foundations.MixedRadixExpansion.append_interval hm hv)

theorem horizontal_first (V : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ l+d) (hm : Γ ⊢[PRAAx] lt M (size p t l)) :
    Γ ⊢[PRAAx] mul p t N l (horizontal p t l M V) (vertical p l d l (unit p l) zero) ≐ M := by
  have h := le_trans Common.one_le_two hp
  exact (mul_horizontal_vertical _ _ _ _ h hn hm).eqTrans
    ((add_eq _ _ _ (mul_unit hp hm) (mul_zero _ _ _ _ h)).eqTrans (add_zero h hm))

theorem horizontal_last (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (hv : Γ ⊢[PRAAx] lt V (size p t d)) :
    Γ ⊢[PRAAx] mul p t N d (horizontal p t l M V) (vertical p l d d zero (unit p d)) ≐ V := by
  have h := le_trans Common.one_le_two hp
  exact (mul_horizontal_vertical _ _ _ _ h hn hm).eqTrans
    ((add_eq _ _ _ (mul_zero _ _ _ _ h) (mul_unit hp hv)).eqTrans
      ((add_comm _ _ _ _ h).eqTrans (add_zero h hv)))

theorem inverse_on_parts (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (e : Γ ⊢[PRAAx] mul p N t N W (horizontal p t l M V) ≐ unit p N) :
    Γ ⊢[PRAAx] (mul p N t l W M ≐ vertical p l d l (unit p l) zero) ⋏
      mul p N t d W V ≐ vertical p l d d zero (unit p d) := by
  have h := le_trans Common.one_le_two hp
  exact .andI ((mul_eq _ _ _ _ (.eqRefl _) (horizontal_first _ hp hn hm).eqSymm).eqTrans
    (frame_recovers hp e (vertical_lt _ _ _ h hn)))
    ((mul_eq _ _ _ _ (.eqRefl _) (horizontal_last hp hn hm hv).eqSymm).eqTrans
      (frame_recovers hp e (vertical_lt _ _ _ h hn)))

theorem product_parts (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (hw : Γ ⊢[PRAAx] lt W (size p N t)) (hx : Γ ⊢[PRAAx] lt X (size p l k))
    (hy : Γ ⊢[PRAAx] lt Y (size p d k))
    (e : Γ ⊢[PRAAx] mul p N t k W M ≐ vertical p l d k X Y) :
    Γ ⊢[PRAAx] (mul p l t k (upperPart p l d t W) M ≐ X) ⋏
      mul p d t k (lowerPart p l d t W) M ≐ Y :=
  vertical_components hp (mul_lt _ _ _ _ _ hp) (mul_lt _ _ _ _ _ hp) hx hy
    ((vertical_mul_right _ _ _ _ _ hp hn).eqSymm.eqTrans
      ((mul_eq _ _ _ _ (vertical_parts hp hn hw) (.eqRefl _)).eqTrans e))

theorem horizontal_inverse_parts (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] N ≐ l+d)
    (hm : Γ ⊢[PRAAx] lt M (size p t l)) (hv : Γ ⊢[PRAAx] lt V (size p t d))
    (hw : Γ ⊢[PRAAx] lt W (size p N t))
    (e : Γ ⊢[PRAAx] mul p N t N W (horizontal p t l M V) ≐ unit p N) :
    let L := upperPart p l d t W
    let R := lowerPart p l d t W
    Γ ⊢[PRAAx] ((mul p l t l L M ≐ unit p l) ⋏ (mul p l t d L V ≐ zero)) ⋏
      ((mul p d t l R M ≐ zero) ⋏ (mul p d t d R V ≐ unit p d)) := by
  have h := le_trans Common.one_le_two hp
  have a := inverse_on_parts hp hn hm hv e
  have b := product_parts h hn hw (unit_lt _ h) (zero_lt _ _ h) a.andE₁
  have c := product_parts h hn hw (zero_lt _ _ h) (unit_lt _ h) a.andE₂
  exact .andI (.andI b.andE₁ c.andE₁) (.andI b.andE₂ c.andE₂)

#print axioms horizontal_inverse_parts

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
