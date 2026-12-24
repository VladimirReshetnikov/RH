import IPRADerivations.Foundations.BoundedClassIndices
import IPRADerivations.Foundations.BoundedInverse

/-! # Exhausting a bounded quotient by labelled examples

Suppose at most M classes occur and some element is exhibited for
each label below M. If labels are unchanged by passage to the class
representative, each element belongs to the class of the example
with its label. Even the range bound for arbitrary labels follows. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open BoundedInverse

variable {n : ℕ} {Γ : List (Fm PTm n)} {N M z i j : PTm n}
variable {E : PTm 3} {F L : PTm 2}

def stable (E : PTm 3) (L : PTm 2) (N z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    inst2 L (rep E (Syn.shift N) (Syn.shift z)
      (index E (Syn.shift N) (Syn.shift z) (var 0))) (Syn.shift z) ≐
    inst2 L (var 0) (Syn.shift z))
ipra_subst stable [subst_inst2,subst_rep,subst_index]

theorem stable_at (h : Γ ⊢[PRAAx] stable E L N z) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] inst2 L (rep E N z (index E N z i)) z ≐ inst2 L i z := by
  ipra_elim h at i with [hi] using [stable,subst_inst2,subst_rep,subst_index]

private def toIndex (E : PTm 3) (F : PTm 2) : PTm 2 :=
  index E (fstT (var 1)) (sndT (var 1)) (inst2 F (var 0) (sndT (var 1)))

private def toLabel (E : PTm 3) (L : PTm 2) : PTm 2 :=
  inst2 L (rep E (fstT (var 1)) (sndT (var 1)) (var 0)) (sndT (var 1))

private theorem at_index (E : PTm 3) (F : PTm 2) (N z i : PTm n) :
    Γ ⊢[PRAAx] inst2 (toIndex E F) i (pairT N z) ≐ index E N z (inst2 F i z) := by
  ipra_eval! [toIndex,subst_index,subst_inst2]

private theorem at_label (E : PTm 3) (L : PTm 2) (N z j : PTm n) :
    Γ ⊢[PRAAx] inst2 (toLabel E L) j (pairT N z) ≐ inst2 L (rep E N z j) z := by
  ipra_eval! [toLabel,subst_inst2,subst_rep]

private theorem index_range (h : Γ ⊢[PRAAx] laws E N z)
    (cap : Γ ⊢[PRAAx] le (size E N z) M) (into : Γ ⊢[PRAAx] boundedInto F M N z) :
    Γ ⊢[PRAAx] boundedRange (toIndex E F) M (pairT N z) := by
  unfold boundedRange boundedInto
  ipra_enter [hi] with [h,cap,into] using [subst_laws,subst_size,subst_boundedInto,subst_pairT]
  have b := bounded_into_at F _ _ _ _ into hi
  exact lt_congr (at_index E F _ _ _).eqSymm (.eqRefl _) (le_trans (index_spec h b).andE₂ cap)

private theorem label_left (labels : Γ ⊢[PRAAx] stable E L N z)
    (into : Γ ⊢[PRAAx] boundedInto F M N z) (back : Γ ⊢[PRAAx] boundedLeftInv F L M z z) :
    Γ ⊢[PRAAx] boundedLeftInv (toIndex E F) (toLabel E L) M (pairT N z) (pairT N z) := by
  unfold boundedLeftInv
  ipra_enter [hi] with [labels,into,back] using
    [subst_stable,subst_boundedInto,subst_boundedLeftInv,subst_pairT]
  have b := bounded_into_at F _ _ _ _ into hi
  refine (congrInst2 (toLabel E L) (at_index E F _ _ _) (.eqRefl _)).eqTrans ?_
  exact (at_label E L _ _ _).eqTrans ((stable_at labels b).eqTrans
    (bounded_left_inv_at F L _ _ _ _ back hi))

theorem class_of_label (h : Γ ⊢[PRAAx] laws E N z)
    (cap : Γ ⊢[PRAAx] le (size E N z) M) (labels : Γ ⊢[PRAAx] stable E L N z)
    (into : Γ ⊢[PRAAx] boundedInto F M N z) (back : Γ ⊢[PRAAx] boundedLeftInv F L M z z)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] lt (inst2 L i z) M ⋏ inst3 E i (inst2 F (inst2 L i z) z) z ≐ zero := by
  have eq := (at_label E L N z _).eqTrans (stable_at labels hi)
  have r := bounded_right_of_left_at _ _ _ _ _ _
    (index_range h cap into) (label_left labels into back) (le_trans (index_spec h hi).andE₂ cap)
  have bound := lt_congr eq (.eqRefl _) r.andE₁
  refine .andI bound (related_of_index h hi (bounded_into_at F _ _ _ _ into bound) ?_)
  exact r.andE₂.eqSymm.eqTrans ((congrInst2 (toIndex E F) eq (.eqRefl _)).eqTrans
    (at_index E F N z _))

#print axioms subst_stable
#print axioms stable_at
#print axioms class_of_label

end LeanProofs.IPRA.Foundations.BoundedClasses
