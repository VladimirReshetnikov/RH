import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassMoveForward
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassTranslationFixed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassOperationSymmetry
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableTagClosure
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableLabelAction

/-! # The computed label action for a tagged table

For a selected factor it suffices to test the shifted principal
class. Every factor needs just the forward translation law. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B J : PTm 1} {F G W : PTm 2}
  {P Q : PTm 3} {N : PTm 1}
open LeanProofs.IPRA.Foundations

structure TagFactors (b : ClassTable) (M : PRAModel) (x : M.V) (W : PTm 2) (N J : PTm 1)
    (F G : PTm 2) (P Q : PTm 3) : Prop where
  shifts : ∀ t, lt t J ∈ theory M x →
    (b.tagImage F G).Translates M x P Q (b.right t) (b.modulus t)
  selected : ∀ t, lt t J ∈ theory M x → lt t N ∈ theory M x →
    WeightedSelection.selected M x W t (var 0) →
    ((b.tagImage F G).label (b.step t b.principal) ≐ zero) ∈ theory M x

theorem Valid.tag_action (h : b.Valid M x J) (law : (b.tagImage F G).TagLaws M x P Q)
    (f : b.TagFactors M x W N J F G P Q) (cl : (b.tagImage F G).Closed M x P Q) :
    let c := b.tagImage F G
    b.LabelAction M x W N J c.card (c.operation P Q) := by
  intro c
  have ord : orderData c.E c.e c.d c.D ∈ theory M x := h.ord
  refine ⟨fun a j _ => ?_,fun _ hj => law.operation_unit ord hj,?_⟩
  · exact ipra_fact [ord] => ClassImage.operation_lt ord P Q a j
  intro t ht
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  have rev := ipra_fact [ord,pair] => kernelPair_swap ord.andE₁.andE₁ pair
  have cov : c.Translates M x P Q (b.right t) (b.modulus t) := f.shifts t ht
  refine ⟨c.move (b.right t) (b.modulus t),c.move (b.left t) (b.modulus t),var 0,
    ClassImage.move_forward ord rev (cov.respects ord rev law),?_,?_⟩
  · exact fun _ _ ha hj => cl.action ord law rev cov ha hj
  · exact fun hn keep => cov.fixes ord rev law (f.selected t ht hn keep)

#print axioms Valid.tag_action

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
