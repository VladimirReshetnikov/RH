import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRadicalUpdate
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSelectorFactor

/-! # Shear factors for intersections of different subspaces -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N a b k s t A B K P D J R X U V Y Z : PTm n}

/-- A basis K starting with the intersection J of the coordinate b-space
and the image by A of a k-frame P. The two factors use unrelated dimensions. -/
def mixedMeet (p N a s b t k A P K B J U V Y Z : PTm n) :=
  mul p N N N K B ≐ A ⋏
  mul p N N a K (headIn p a s) ≐ J ⋏
  mul p N b a (headIn p b t) U ≐ J ⋏
  mul p N k a (mul p N N k A P) V ≐ J ⋏
  mul p s N N (tailOut p a s) B ≐ add p s N (mul p s t N Y (mul p t N N (tailOut p b t) A)) Z ⋏
  mul p s N k Z P ≐ zero

ipra_subst mixedMeet [subst_mul,subst_add,subst_headIn,subst_tailOut]

theorem mixedMeet_factor (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] N ≐ a+s) (hb : Γ ⊢[PRAAx] N ≐ b+t)
    (hA : Γ ⊢[PRAAx] lt A (size p N N)) (hB : Γ ⊢[PRAAx] lt B (size p N N))
    (hx : Γ ⊢[PRAAx] lt X (size p a s)) (h : Γ ⊢[PRAAx] mixedMeet p N a s b t k A P K B J U V Y Z) :
    let L := through p b a s t U X Y
    let R := through p k a s N V X Z
    Γ ⊢[PRAAx] mul p k N k R P ≐ zero ⋏
      mul p N N N K (mul p N N N (blockShear p N a s X) B) ≐
      mul p N N N (blockShear p N b t L) (mul p N N N A (frameShear p N k P R)) := by
  have m := h.andE₂.andE₂
  have r := m.andE₂.andE₂
  exact .andI (through_kills _ _ (le_trans Common.one_le_two hp) r.andE₂)
    ((perturbation_expand hp ha hB hx h.andE₁ h.andE₂.andE₁).eqTrans
      ((perturbation_split _ hp hb hA m.andE₁ r.andE₁).eqTrans
        (blockShear_frameShear _ _ hp hb m.andE₁ m.andE₂.andE₁).eqSymm))

theorem sub_kills (hp : Γ ⊢[PRAAx] le one p)
    (hd : Γ ⊢[PRAAx] lt D (size p s N)) (e : Γ ⊢[PRAAx] mul p s N k A P ≐ mul p s N k D P) :
    Γ ⊢[PRAAx] mul p s N k (sub p s N D A) P ≐ zero := by
  have h := (add_mul s N k A (sub p s N D A) P hp).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (add_sub_left A hp hd) (.eqRefl _)).eqTrans
      (e.eqSymm.eqTrans (add_zero hp (mul_lt _ _ _ _ _ hp)).eqSymm))
  exact (sub_add_left _ hp (mul_lt _ _ _ _ _ hp)).eqSymm.eqTrans
    ((add_eq _ _ _ h (.eqRefl _)).eqTrans (sub_add_left _ hp (zero_lt _ _ hp)))

#print axioms mixedMeet_factor
#print axioms sub_kills

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
