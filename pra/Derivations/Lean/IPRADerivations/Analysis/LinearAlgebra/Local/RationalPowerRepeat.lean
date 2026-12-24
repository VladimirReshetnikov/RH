import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerShift

/-! # Repeating a gap in the column orbit

A collision at i and h+i gives an arbitrarily long period starting at
i. A common shift then puts any multiple of h beyond i at both ends. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalPowerOrbit

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L d x M i j : PTm n}

theorem repeat_gap (r : PTm n) {h : PTm n} (il : Γ ⊢[PRAAx] integerRect L d d)
    (ix : Γ ⊢[PRAAx] integerRect x d one) (hm : Γ ⊢[PRAAx] le one M)
    (eq : Γ ⊢[PRAAx] residue L d x M i ≐ residue L d x M (h+i)) :
    Γ ⊢[PRAAx] residue L d x M i ≐ residue L d x M (h*r+i) := by
  ipra_binduct r using [subst_residue]
  · ipra_rw [mul_zero, zero_add] using [subst_residue]
  · ipra_step [ih] with [il,ix,hm,eq] using [subst_integerRect,subst_residue]
    ipra_rw [mul_succ, add_assoc] using [subst_residue]
    exact ih.eqTrans (shift_residue _ il ix hm eq)

theorem double_of_gap {k : PTm n} (il : Γ ⊢[PRAAx] integerRect L d d)
    (ix : Γ ⊢[PRAAx] integerRect x d one) (hm : Γ ⊢[PRAAx] le one M)
    (hi : Γ ⊢[PRAAx] le i k)
    (eq : Γ ⊢[PRAAx] residue L d x M i ≐ residue L d x M (k+i)) :
    Γ ⊢[PRAAx] residue L d x M k ≐ residue L d x M (k+k) := by
  let s := monus k i
  have e : Γ ⊢[PRAAx] s+i ≐ k := (add_comm s i).eqTrans (eq_add_of_le hi).eqSymm
  have f : Γ ⊢[PRAAx] s+(k+i) ≐ k+k := by
    ipra_rw [add_comm k i, ← add_assoc, e]
  have step := shift_residue s il ix hm eq
  ipra_rw [e, f] at step using [subst_residue]
  exact step

#print axioms repeat_gap
#print axioms double_of_gap

end LeanProofs.IPRA.Analysis.RationalPowerOrbit
