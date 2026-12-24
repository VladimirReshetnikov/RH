import IPRADerivations.Foundations.GeneratedModels.FirstCoverEnumeration

/-! # Coding a target by the rank of its first cover -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)
open FirstZeroTest (first subst_first)
open FilteredEnumeration (rank_lt_of_kept sel_rank)

def code {n : ℕ} (R : PTm 3) (N y i : PTm n) := length R (first R N i y) y

ipra_subst code [subst_length,subst_first]

variable {M : PRAModel} {x : M.V} {R : PTm 3} {N y i j : PTm 1}

theorem Laws.code_spec (h : Laws M x R N y) (hi : lt i N ∈ theory M x)
    (hit : Matches M x R y i i) :
    lt (code R N y i) (length R N y) ∈ theory M x ∧
      Matches M x R y (entry R N y (code R N y i)) i := by
  obtain ⟨hk,ok,matchK⟩ := h.retained hi hi hit
  have kept := mem_neg_iff.mpr ok
  constructor
  · ipra_derive [hk,kept]
    exact rank_lt_of_kept (keep R) kept hk
  · unfold Matches at matchK ⊢
    ipra_derive [hk,kept,matchK]
    exact (congrInst3 R (sel_rank (keep R) hk kept) (.eqRefl i) (.eqRefl y)).eqTrans matchK

theorem entry_unique (hi : lt i (length R N y) ∈ theory M x)
    (hj : lt j (length R N y) ∈ theory M x)
    (ij : Matches M x R y (entry R N y i) (entry R N y j))
    (ji : Matches M x R y (entry R N y j) (entry R N y i)) :
    (i ≐ j) ∈ theory M x := by
  have cases : (lt j i ⋎ le i j) ∈ theory M x := by
    ipra_derive []
    exact lt_or_le j i
  rcases mem_or_iff.mp cases with lt | le
  · exact False.elim (separated lt hi ji)
  rcases mem_or_iff.mp (ipra_fact [le] => lt_or_eq_of_le le) with lt | eq
  · exact False.elim (separated lt hj ij)
  exact eq

#print axioms subst_code
#print axioms Laws.code_spec
#print axioms entry_unique

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
