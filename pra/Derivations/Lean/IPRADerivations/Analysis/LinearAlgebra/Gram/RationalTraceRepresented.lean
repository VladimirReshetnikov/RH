import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLabelQuotient

/-! # Represented quotients of a trace order

A finite reader only needs to label the prepared entries of the
table. Every target must be represented by a pair, but neither its
column nor its norm factor needs a prescribed size bound. Different
quotients may have unrelated readers and label relations. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder

open_ipra
open LeanProofs.IPRA.Combinatorics.TranslationLabels (completion)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInto)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (Uses)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalBoundedInputs (ReductionAt PairLabels represented capacity capacity_two)

variable {M : PRAModel} {x : M.V} {Γ : List (Fm PTm 1)}
variable {A : TraceOrder 1} {c R : PTm 1}

def representedQuotient (A : TraceOrder 1) (c R : PTm 1) (M : PRAModel) (x : M.V) : Prop :=
  ∃ (f : PTm 2) (g : PTm 3) (y : PTm 1) (T : PTm 1 → PTm 1 → PTm 1 → Prop),
    PairLabels M x A.E A.a A.dim (capacity A.dim c) f g y T ∧
    boundedInto f (A.indexCount c) R y ∈ theory M x ∧ completion g R y ∈ theory M x ∧
    ∀ i, lt i R ∈ theory M x → represented M x A.E A.dim T i

theorem IndexData.reduction_at (h : IndexData Γ A c) (used : Uses (theory M x) Γ) :
    ReductionAt M x A.E A.a A.dim (capacity A.dim c) c :=
  ⟨of_derivation used h.field,of_derivation used h.valid.andE₂.andE₂.andE₁,
    of_derivation used h.unit,of_derivation used h.valid.andE₁,
    of_derivation used (capacity_two h.dimension h.positive),of_derivation used h.entries,
    of_derivation used (le_refl _)⟩

theorem IndexData.represented_dvd (h : IndexData Γ A c) (used : Uses (theory M x) Γ)
    (rep : A.representedQuotient c R M x) : LeanProofs.IPRA.dvd R (A.indexOrder c) ∈ theory M x := by
  obtain ⟨f,g,y,T,labels,bound,law,cover⟩ := rep
  exact labels.dvd_of_represented (h.reduction_at used) bound law cover

#print axioms IndexData.reduction_at
#print axioms IndexData.represented_dvd

end LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder
