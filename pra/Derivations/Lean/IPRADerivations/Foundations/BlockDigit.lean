import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Foundations.RuntimePermutationWords

/-! # Reading a digit inside a fixed-width block

In radix p^d, position i stores the d consecutive radix-p digits
starting at d*i. The input need not be bounded by a word length. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.RuntimePermutationWords

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d j : PTm n}

theorem digit_prefix (x : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit p (rem x (pw p d)) j ≐ digit p x j := by
  let k := monus d (succ j)
  let L := pw p j
  have hL := Common.pos_of_one_le (pw_one_le hp j)
  have hB := Common.pos_of_one_le (Common.one_le_mul _ _ (pw_one_le hp j) hp)
  have e : Γ ⊢[PRAAx] pw p d ≐ L*p*pw p k :=
    (congrAp2 powF (eq_add_of_le hj) (.eqRefl p)).eqTrans
      ((pw_add p (succ j) k).eqTrans (congrMul (pw_succ p j) (.eqRefl _)))
  have low (y : PTm n) : Γ ⊢[PRAAx] quo (rem y (L*p)) L ≐ digit p y j :=
    (div_mod_unique_at hL (Division.div_mod_mul hL (Common.pos_of_one_le hp)).andE₂
      (div_mod_at hL).andE₂).andE₁
  have eq := Division.rem_rem_of_mul (x := x) hB (Common.pos_of_one_le (pw_one_le hp d)) e
  exact (low _).eqSymm.eqTrans ((congrAp2 quoF eq (.eqRefl _)).eqTrans (low x))

theorem digit_quotient (x i j : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] digit p (quo x (pw p i)) j ≐ digit p x (i+j) := by
  have q := Division.div_mod_mul (x := x) (Common.pos_of_one_le (pw_one_le hp i))
    (Common.pos_of_one_le (pw_one_le hp j))
  exact congrAp2 remF (q.andE₁.eqSymm.eqTrans (congrAp2 quoF (.eqRefl _) (pw_add p i j).eqSymm)) (.eqRefl _)

theorem digit_block (x i : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] digit p (digit (pw p d) x i) j ≐ digit p x (d*i+j) := by
  refine (digit_prefix _ hp hj).eqTrans ?_
  ipra_rw [pw_pow p d i] using [subst_digit,quo]
  exact digit_quotient x _ j hp

#print axioms digit_prefix
#print axioms digit_quotient
#print axioms digit_block

end LeanProofs.IPRA.Foundations.RuntimePermutationWords
