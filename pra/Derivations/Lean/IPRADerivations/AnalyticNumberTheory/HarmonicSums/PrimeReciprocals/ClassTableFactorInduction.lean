import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedPredecessor
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Induction along the factors of a class table

A bounded test propagates from the unit to every occupied row
when it is preserved by multiplication from an earlier row. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (BoundedTest strong_bounded_induction)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {J : PTm 1}

theorem Predecessors.induction (h : b.Predecessors M x J)
    {P : PTm 1 → Prop} {φ : Fm PTm 2} (q : BoundedTest φ)
    (read : ∀ l, φ.subst (Syn.inst l) ∈ theory M x ↔ P l)
    (base : P zero)
    (step : ∀ l t s, lt l b.count ∈ theory M x → lt t J ∈ theory M x →
      lt s l ∈ theory M x → (b.mul t s ≐ l) ∈ theory M x → P s → P l) :
    ∀ l, lt l b.count ∈ theory M x → P l := by
  refine strong_bounded_induction b.count q read ?_
  intro l hl prior
  by_cases hz : (l ≐ zero) ∈ theory M x
  · apply (read l).mp
    ipra_derive [hz,start := (read zero).mpr base]
    refine Prf.eqSubst φ (Syn.inst zero) (Syn.inst l) ?_ start
    intro i
    cases i using Fin.cases
    · exact hz.eqSymm
    · exact .eqRefl _
  obtain ⟨t,s,ht,hs,eq⟩ := h l hl hz
  exact step l t s hl ht hs eq (prior s hs)

#print axioms Predecessors.induction

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
