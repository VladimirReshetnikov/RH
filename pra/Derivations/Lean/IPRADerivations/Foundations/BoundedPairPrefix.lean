import IPRADerivations.Foundations.BoundedLabelPairs

/-! # Reading a bounded set of pairs from an initial segment

If at most M distinct pairs occur and the first M second coordinates
are their own indices, the second coordinate of any row selects a
matching row in that prefix. Different tables can use the same list
of first coordinates. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open BoundedInverse

variable {n : ℕ} {Γ : List (Fm PTm n)} {i M N z x : PTm n} {B L V : PTm 2}

theorem pair_determined_of_prefix (cap : Γ ⊢[PRAAx] le (size (joint B L) N z) M)
    (len : Γ ⊢[PRAAx] le M N)
    (back : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 L (var 0) (Syn.shift z) ≐ var 0))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 L i z) M ⋏ inst2 B i z ≐ inst2 B (inst2 L i z) z := by
  have into : Γ ⊢[PRAAx] boundedInto (var 0) M N z := by
    unfold boundedInto
    ipra_enter [hj] with [len]
    exact le_trans hj len
  exact pair_determined (F := var 0) cap into back hi

theorem appended_pair (cap : Γ ⊢[PRAAx] le (size (joint B L) (succ M) z) M)
    (back : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 L (var 0) (Syn.shift z) ≐ var 0))
    (values : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      inst2 B (var 0) (Syn.shift z) ≐ inst2 V (var 0) (Syn.shift x))) :
    Γ ⊢[PRAAx] lt (inst2 L M z) M ⋏ inst2 B M z ≐ inst2 V (inst2 L M z) x := by
  have h := pair_determined_of_prefix (i := M) cap (le_succ_self M) back (le_refl (succ M))
  have hi := h.andE₁
  refine .andI hi (h.andE₂.eqTrans ?_)
  ipra_elim values at (inst2 L M z) with [hi] using [subst_inst2]

#print axioms pair_determined_of_prefix
#print axioms appended_pair

end LeanProofs.IPRA.Foundations.BoundedClasses
