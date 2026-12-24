import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Range and strict order of selected indices at a model point -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.OrderedSelection

open_ipra
open ModelCompleteness (PRAModel)
open FilteredEnumeration (rank sel)

variable {M : PRAModel} {x : M.V} {i j N y : PTm 1}

theorem selection_strict (K : PTm 2) (hi : lt i j ∈ theory M x)
    (hj : lt j (rank K N y) ∈ theory M x) :
    lt (sel K i N y) (sel K j N y) ∈ theory M x :=
  ipra_fact [hi,hj] => FilteredEnumerationCode.selected_increasing K N y i j hi hj

theorem selection_iff (K : PTm 2) :
    (∃ j, lt j (rank K N y) ∈ theory M x ∧ (sel K j N y ≐ i) ∈ theory M x) ↔
      lt i N ∈ theory M x ∧ (inst2 K i y ≐ zero) ∉ theory M x := by
  constructor
  · rintro ⟨j,hj,eq⟩
    have s := ipra_fact [hj] => FilteredEnumeration.sel_spec K hj
    constructor
    · ipra_derive [eq,s]
      exact lt_congr eq (.eqRefl _) s.andE₁
    · apply mem_neg_iff.mp
      ipra_derive [eq,s]
      exact .impI (s.andE₂.andE₁.wk.impE ((congrInst2 K eq (.eqRefl y)).wk.eqTrans Prf.hyp0))
  · rintro ⟨hi,keep⟩
    have ok := mem_neg_iff.mpr keep
    refine ⟨rank K i y,?_,?_⟩
    · ipra_derive [hi,ok]
      exact FilteredEnumeration.rank_lt_size K hi ok
    · ipra_derive [hi,ok]
      exact FilteredEnumeration.sel_rank K hi ok

#print axioms selection_strict
#print axioms selection_iff

end LeanProofs.IPRA.Foundations.GeneratedModels.OrderedSelection
