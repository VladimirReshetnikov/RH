import IPRADerivations.Core.Division
import IPRADerivations.Foundations.PowerTactics

/-! # Keeping a multiple of a prescribed number of blocks

If there is room for A+1 periods, discarding the last incomplete
period keeps at least A/(A+1) of the entries. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RetainedBlocks

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A C P h : PTm n}

theorem retained (hp : Γ ⊢[PRAAx] le one P)
    (room : Γ ⊢[PRAAx] le ((A+one)*P) C) :
    Γ ⊢[PRAAx] le (A*C) (P*quo C P*(A+one)) := by
  have div := div_mod_at (x := C) (Common.pos_of_one_le hp)
  have tail : Γ ⊢[PRAAx] le (rem C P) P := le_of_lt div.andE₂
  have small := le_trans (mul_le_mul_left (A+one) tail) room
  have loss : Γ ⊢[PRAAx] le ((A+one)*rem C P) (P*quo C P+rem C P) :=
    le_congr (.eqRefl _) div.andE₁ small
  apply le_congr (congrMul (.eqRefl A) div.andE₁.eqSymm) (.eqRefl _)
  ipra_le sl loss

theorem whole_blocks (hh : Γ ⊢[PRAAx] le one h) (hp : Γ ⊢[PRAAx] le one P)
    (room : Γ ⊢[PRAAx] le ((A+one)*P) C) :
    let M := h*(P*quo C P)
    Γ ⊢[PRAAx] le one M ⋏ le M (h*C) ⋏ le (A*(h*C)) (M*(A+one)) := by
  intro M
  have hd := Common.pos_of_one_le hp
  have enough : Γ ⊢[PRAAx] le (P*one) C := by ipra_le sl room + 𝔞 A*𝔞 P
  have hq := Division.le_quo_of_mul_le hd enough
  refine .andI (Common.one_le_mul _ _ hh (Common.one_le_mul _ _ hp hq))
    (.andI (mul_le_mul_left h (Division.mul_quo_le hd)) ?_)
  dsimp only [M]
  ipra_le 𝔞 h*sl (retained hp room)

#print axioms retained
#print axioms whole_blocks

end LeanProofs.IPRA.Analysis.RetainedBlocks
