import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedFrameComparison

/-! # Reversing a shear move in a different frame

The solution travels at modulus M and the label at its divisor q.
The same inverse blocks recover both words after reducing them at q
for the label. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {q M h b r c t W T W' T' H J H' J' R z : PTm n}

def reverseWord (M c b r t H z J : PTm n) :=
  sub M c t zero (through M c b r t H z J)

def reverseLabel (q M c b r t H R J : PTm n) :=
  reverseWord q c b r t (changeBase M q c b H) R (changeBase M q r t J)

ipra_subst reverseWord [subst_sub,subst_through]
ipra_subst reverseLabel [subst_reverseWord,subst_changeBase]

theorem frameComparison_reversal (hq : Γ ⊢[PRAAx] le two q) (e : Γ ⊢[PRAAx] M ≐ h*q)
    (cmp : Γ ⊢[PRAAx] frameComparison M b r c t W T W' T' H J H' J')
    (move : Γ ⊢[PRAAx] shearMove q M b r W T h R z) :
    let S := reverseLabel q M c b r t H R J
    let y := reverseWord M c b r t H z J
    Γ ⊢[PRAAx] shearMove q M c t W' T' h S y ⋏
      reverseLabel q M b c t r H' S J' ≐ R ⋏ reverseWord M b c t r H' y J' ≐ z := by
  have target := frameComparison_move hq e cmp move
  have hd := dvd_of_multiple (e.eqTrans (IPRA.mul_comm _ _))
  unfold frameComparison at cmp
  ipra_obtain ⟨hm,hh,_,jj,_⟩ := cmp
  exact ipra_and [(shearMove_reverse hm hq e target).andE₁,
    through_reverse hq (changeBase_retraction hq hm hd hh) (changeBase_retraction hq hm hd jj) move.andE₁,
    through_reverse hm hh jj move.andE₂.andE₁]

#print axioms frameComparison_reversal

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
