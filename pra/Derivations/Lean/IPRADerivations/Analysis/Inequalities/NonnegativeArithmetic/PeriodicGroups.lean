import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RetainedBlocks

/-! # Rounding by periods of groups of a prescribed size -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RetainedBlocks

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {N P G A : PTm n}

def groups (N P G : PTm n) := P*quo N (P*G)

ipra_subst groups [quo,subst_ap2]

theorem groups_spec (hp : Γ ⊢[PRAAx] le one P) (hg : Γ ⊢[PRAAx] le one G)
    (room : Γ ⊢[PRAAx] le ((A+one)*(P*G)) N) :
    let C := groups N P G
    Γ ⊢[PRAAx] le one (quo N (P*G)) ⋏ le (C*G) N ⋏ le (A*N) (C*G*(A+one)) := by
  intro C
  have divisor := Common.one_le_mul _ _ hp hg
  have exactSize : Γ ⊢[PRAAx] P*G*quo N (P*G) ≐ C*G := by
    unfold C groups
    ipra_ring
  have hd := Common.pos_of_one_le divisor
  have enough : Γ ⊢[PRAAx] le (P*G*one) N := by ipra_le sl room + 𝔞 A*𝔞 P*𝔞 G
  exact .andI (Division.le_quo_of_mul_le hd enough)
    (.andI (le_congr exactSize (.eqRefl _) (Division.mul_quo_le hd))
      (le_congr (.eqRefl _) (congrMul exactSize (.eqRefl _)) (retained divisor room)))

#print axioms groups_spec

end LeanProofs.IPRA.Analysis.RetainedBlocks
