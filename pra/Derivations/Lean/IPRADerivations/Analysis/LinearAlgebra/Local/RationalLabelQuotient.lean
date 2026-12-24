import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLabelCompanion
import IPRADerivations.Combinatorics.FiniteQuotients.CompletedLabelModels

/-! # Quotients represented by integral pairs

It suffices that every label be represented by some integral column
and a coprime norm factor. No bound on either is needed. Reduction
with the unit in the first slot, followed by completion with the
same unit in the second slot, recovers the original label. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.RationalBoundedInputs

open_ipra
open LeanProofs.IPRA.Combinatorics.TranslationLabels (completion realizes hasLabel onto
  dvd_order_of_completion hasLabel_of_completed onto_of_named)
open LeanProofs.IPRA.DiophantineNumberTheory.CoprimeFactor (good)
open LeanProofs.IPRA.Foundations.BoundedInverse (boundedInto bounded_into_at)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RationalIntegralBlocks (integerRect)
open RationalIntegralRepresentation (norm)

variable {M : PRAModel} {x : M.V} {E e m C d R y i : PTm 1}
variable {f : PTm 2} {g : PTm 3} {T : PTm 1 → PTm 1 → PTm 1 → Prop}

def represented (M : PRAModel) (x : M.V) (E m : PTm 1)
    (T : PTm 1 → PTm 1 → PTm 1 → Prop) (i : PTm 1) : Prop :=
  ∃ t X, integerRect X m one ∈ theory M x ∧ good t (norm E m X) ∈ theory M x ∧ T t X i

namespace PairLabels

theorem realizes_table (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) :
    realizes operation f g (size m C) (parameters E e m C) y ∈ theory M x := by
  ipra_derive [field := h.field,base := h.base,ie := h.unit,hm := h.pos,hC := h.two_le,
    cap := h.entries,small := h.room,read := labels.respects_table h]
  exact realizes_of_respects f g field base ie hm hC cap small read

theorem has_of_represented (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (bound : boundedInto f (size m C) R y ∈ theory M x)
    (law : completion g R y ∈ theory M x) (hi : lt i R ∈ theory M x)
    (rep : represented M x E m T i) : hasLabel f (size m C) y i ∈ theory M x := by
  obtain ⟨t,X,ix,ok,tag⟩ := rep
  obtain ⟨ho,hz,read⟩ := labels.companion h ix ok tag
  ipra_derive [table := labels.realizes_table h,bound,law,hi,ho,hz,read]
  have hj := bounded_into_at f _ _ _ _ bound ho
  exact hasLabel_of_completed operation f g table law hi hj ho hz (.eqRefl _) read

theorem dvd_of_represented (labels : PairLabels M x E e m C f g y T)
    (h : ReductionAt M x E e m C d) (bound : boundedInto f (size m C) R y ∈ theory M x)
    (law : completion g R y ∈ theory M x)
    (cover : ∀ i, lt i R ∈ theory M x → represented M x E m T i) :
    dvd R (commonOrder E e m C) ∈ theory M x := by
  have sur : onto f (size m C) R y ∈ theory M x :=
    onto_of_named f fun i hi => labels.has_of_represented h bound law hi (cover i hi)
  ipra_derive [table := labels.realizes_table h,hC := h.two_le,bound,sur,law]
  exact dvd_order_of_completion operation f g (size_pos m (le_trans Common.one_le_two hC))
    bound sur law table

#print axioms realizes_table
#print axioms has_of_represented
#print axioms dvd_of_represented

end PairLabels
end LeanProofs.IPRA.Analysis.RationalBoundedInputs
