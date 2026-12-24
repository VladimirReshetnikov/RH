import IPRADerivations.Foundations.GeneratedModels.FirstCover

/-! # The first matching index survives the filter

The relation may be asymmetric. If a still earlier index covered
the first match, transitivity would contradict its minimality. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)
open FirstZeroTest (first first_spec)

def Matches (M : PRAModel) (x : M.V) (R : PTm 3) (y i j : PTm 1) :=
  (inst3 R i j y ≐ zero) ∈ theory M x

structure Laws (M : PRAModel) (x : M.V) (R : PTm 3) (N y : PTm 1) : Prop where
  self : ∀ i j, lt i N ∈ theory M x → lt j N ∈ theory M x →
    Matches M x R y i j → Matches M x R y i i
  trans : ∀ i j k, lt i N ∈ theory M x → lt j N ∈ theory M x → lt k N ∈ theory M x →
    Matches M x R y i j → Matches M x R y j k → Matches M x R y i k

variable {M : PRAModel} {x : M.V} {R : PTm 3} {N y i j : PTm 1}

theorem Laws.retained (h : Laws M x R N y) (hi : lt i N ∈ theory M x)
    (hj : lt j N ∈ theory M x) (hit : Matches M x R y j i) :
    let k := first R N i y
    lt k N ∈ theory M x ∧ (inst2 (keep R) k y ≐ zero) ∉ theory M x ∧ Matches M x R y k i := by
  intro k
  have hk : lt k N ∈ theory M x := by
    have cases : (lt k N ⋎ le N k) ∈ theory M x := by
      ipra_derive []
      exact lt_or_le k N
    rcases mem_or_iff.mp cases with yes | no
    · exact yes
    · have lt := ipra_fact [hj,no] => lt_of_lt_of_le hj no
      exact False.elim (mem_neg_iff.mp
        (ipra_fact [lt] => (first_spec R N i y j).andE₂.andE₂.impE lt) hit)
  have found := ipra_fact [hk] => (first_spec R N i y zero).andE₂.andE₁.impE hk
  refine ⟨hk,(keep_iff R k y).mpr ⟨h.self _ _ hk hi found,?_⟩,found⟩
  intro l hl earlier
  have inside := ipra_fact [hl,hk] => lt_of_lt_of_le hl (le_of_lt hk)
  have miss := ipra_fact [hl] => (first_spec R N i y l).andE₂.andE₂.impE hl
  exact mem_neg_iff.mp miss (h.trans _ _ _ inside hk hi earlier found)

#print axioms Laws.retained

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
