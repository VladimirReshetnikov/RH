import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPowerRepeat

/-! # A positive bounded exponent with the same column residue at its double

For i < j witnessing a collision, take k = (j − i)(i + 1). This
multiple of the gap exceeds i even when the orbit starts with a
nonperiodic segment. The matrix can be singular and the modulus can
be any positive integer. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalPowerOrbit

open_ipra
open RationalIntegralBlocks (integerRect subst_integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L d x M i j : PTm n}

def exponent (L d x M : PTm n) :=
  monus (second L d x M) (first L d x M) * succ (first L d x M)

ipra_subst exponent [subst_first,subst_second]

theorem double_residue (il : Γ ⊢[PRAAx] integerRect L d d)
    (ix : Γ ⊢[PRAAx] integerRect x d one) (hm : Γ ⊢[PRAAx] le one M) :
    let k := exponent L d x M
    Γ ⊢[PRAAx] le one k ⋏ le k (pw M d * pw M d) ⋏
      (residue L d x M k ≐ residue L d x M (k+k)) := by
  intro k
  let i := first L d x M
  let j := second L d x M
  let h := monus j i
  ipra_rcases collision L d x hm as ⟨ltij,top,same⟩
  have gap := Common.one_le_monus_of_lt i j ltij
  have large : Γ ⊢[PRAAx] lt i k :=
    le_congr (one_mul (succ i)) (.eqRefl _) (mul_le_mul_right (succ i) gap)
  have bound := Common.mul_le_mul (le_trans (Common.monus_le_self j i) top) (le_trans ltij top)
  refine .andI (le_trans (Common.one_le_succ i) large) (.andI bound ?_)
  have split : Γ ⊢[PRAAx] j ≐ h+i := (eq_add_of_le (le_of_lt ltij)).eqTrans (add_comm i h)
  ipra_rw [split] at same using [subst_residue]
  exact double_of_gap il ix hm (le_of_lt large) (repeat_gap (succ i) il ix hm same)

#print axioms subst_exponent
#print axioms double_residue

end LeanProofs.IPRA.Analysis.RationalPowerOrbit
