import IPRADerivations.Foundations.GeneratedModels.HistogramFiberEnumeration
import IPRADerivations.Foundations.GeneratedModels.RepeatedSelection

/-! # Certifying repeated products by enumerating lifts

Each selected target may have its own program listing the lifts.
No inverse common to all targets is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.WeightedSelection

open_ipra
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count_of_enumeration)

theorem repeats.of_lifts {M : PRAModel} {x : M.V} {U V S h : PTm 2} {I N z y n : PTm 1}
    (fit : ∀ i, lt i I ∈ theory M x → lt (inst2 h i z) N ∈ theory M x)
    (hit : ∀ i, lt i I ∈ theory M x → selected M x S (inst2 h i z) y)
    (size : ∀ i, lt i I ∈ theory M x → (inst2 V i z ≐ inst2 U (inst2 h i z) y) ∈ theory M x)
    (lifts : ∀ j, lt j N ∈ theory M x → selected M x S j y →
      ∃ (g : PTm 2) (v : PTm 1),
        (∀ r, lt r n ∈ theory M x → lt (inst2 g r v) I ∈ theory M x) ∧
        (∀ r s, lt r n ∈ theory M x → lt s n ∈ theory M x →
          (inst2 g r v ≐ inst2 g s v) ∈ theory M x → (r ≐ s) ∈ theory M x) ∧
        (∀ i, lt i I ∈ theory M x → ((inst2 h i z ≐ j) ∈ theory M x ↔
          ∃ r, lt r n ∈ theory M x ∧ (inst2 g r v ≐ i) ∈ theory M x))) :
    repeats M x V U S h I N z y n := by
  refine ⟨fit,hit,size,?_⟩
  intro j hj selected
  obtain ⟨g,v,into,inj,fiber⟩ := lifts j hj selected
  exact count_of_enumeration h g into inj fiber

#print axioms repeats.of_lifts

end LeanProofs.IPRA.Foundations.WeightedSelection
