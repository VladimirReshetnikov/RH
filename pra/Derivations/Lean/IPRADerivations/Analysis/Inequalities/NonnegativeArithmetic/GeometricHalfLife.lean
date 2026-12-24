import IPRADerivations.Core.Header
import IPRADerivations.Core.CommonLemmas

/-! # Geometric decay in complete blocks

For positive a, each block of a factors a/(a+1) contributes at most
one half. Any additional factors can only decrease the product. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.BinaryDamping

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {a b j : PTm n}

theorem half_block (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] le (two * pw a a) (pw (succ a) a) := by
  have e := (Common.pos_of_one_le ha).eqSymm
  have next : Γ ⊢[PRAAx] succ (pred a) * pw a (pred a) ≐ pw a a :=
    (congrMul e (.eqRefl _)).eqTrans ((mul_comm _ _).eqTrans
      ((pw_succ a (pred a)).eqSymm.eqTrans (congrAp2 powF e (.eqRefl _))))
  exact le_congr ((congrAdd (congrAp2 powF e (.eqRefl _)) next).eqTrans (by ipra_ring))
    (congrAp2 powF e (.eqRefl _)) (pw_bernoulli_unit a (pred a))

theorem blocks (ha : Γ ⊢[PRAAx] le one a) (hj : Γ ⊢[PRAAx] le (a*b) j) :
    Γ ⊢[PRAAx] le (pw two b * pw a j) (pw (succ a) j) := by
  have full : Γ ⊢[PRAAx] le (pw two b * pw a (a*b)) (pw (succ a) (a*b)) :=
    le_congr ((pw_mul_bases _ _ _).eqTrans (congrMul (.eqRefl _) (pw_pow _ _ _)))
      (pw_pow _ _ _) (pw_le_pw b (half_block ha))
  let d := monus j (a*b)
  have append (x : PTm n) : Γ ⊢[PRAAx] pw x (a*b) * pw x d ≐ pw x j :=
    (pw_add x _ _).eqSymm.eqTrans (congrAp2 powF (eq_add_of_le hj).eqSymm (.eqRefl _))
  exact le_congr ((mul_assoc _ _ _).eqTrans (congrMul (.eqRefl _) (append a)))
    (append (succ a)) (Common.mul_le_mul full (pw_le_pw d (le_succ_self a)))

#print axioms half_block
#print axioms blocks

end LeanProofs.IPRA.Analysis.BinaryDamping
