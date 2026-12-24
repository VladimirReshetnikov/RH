import IPRADerivations.Foundations.GeneratedModels.FirstCoverRange
import IPRADerivations.Foundations.GeneratedModels.OrderedSelection

/-! # Enumerating the first covers in increasing order

The retained list covers every target covered by the original
list. No earlier entry covers a later one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)
open FilteredEnumeration (sel sel_spec)
open OrderedSelection (selection_iff selection_strict)

def length {n : ℕ} (R : PTm 3) (N y : PTm n) :=
  FilteredEnumerationCode.count (keep R) N y

def entry {n : ℕ} (R : PTm 3) (N y i : PTm n) := sel (keep R) i N y

ipra_subst length [FilteredEnumerationCode.subst_count]
ipra_subst entry [FilteredEnumerationCode.subst_sel]

variable {M : PRAModel} {x : M.V} {R : PTm 3} {N y i j : PTm 1}

theorem entry_spec (hi : lt i (length R N y) ∈ theory M x) :
    let a := entry R N y i
    lt a N ∈ theory M x ∧ Matches M x R y a a ∧
      ∀ k, lt k a ∈ theory M x → ¬ Matches M x R y k a := by
  have h := ipra_fact [hi] => sel_spec (keep R) hi
  simp only [mem_and_iff] at h
  obtain ⟨bound,ok,_⟩ := h
  exact ⟨bound,(keep_iff R _ _).mp (mem_neg_iff.mp ok)⟩

theorem separated (hi : lt i j ∈ theory M x) (hj : lt j (length R N y) ∈ theory M x) :
    ¬ Matches M x R y (entry R N y i) (entry R N y j) :=
  (entry_spec hj).2.2 _ (selection_strict (keep R) hi hj)

theorem Laws.covers (h : Laws M x R N y) (hi : lt i N ∈ theory M x)
    (hj : lt j N ∈ theory M x) (hit : Matches M x R y j i) :
    ∃ t, lt t (length R N y) ∈ theory M x ∧ Matches M x R y (entry R N y t) i := by
  obtain ⟨hk,ok,matchK⟩ := h.retained hi hj hit
  obtain ⟨t,ht,eq⟩ := (selection_iff (keep R)).mpr ⟨hk,ok⟩
  refine ⟨t,ht,?_⟩
  unfold Matches at matchK ⊢
  ipra_derive [eq,matchK]
  exact (congrInst3 R eq (.eqRefl i) (.eqRefl y)).eqTrans matchK

#print axioms subst_length
#print axioms subst_entry
#print axioms entry_spec
#print axioms separated
#print axioms Laws.covers

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
