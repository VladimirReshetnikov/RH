import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassPresentationKernel
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableAddressInduction

/-! # Computing a presentation of every active class by address induction -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {J k : PTm 1}

theorem Valid.presentations (h : b.Valid M x J) (desc : b.Predecessors M x J)
    (hv : le one b.v ∈ theory M x) (wide : le (pw (classBound b.d b.D) b.d) b.v ∈ theory M x)
    (c : ClassModulus M x b.E b.e b.d b.D k) :
    ClassPresentations M x b.E b.e b.d b.D k := by
  refine ⟨c,?_⟩
  intro j on
  let P := fun a => presentationFound b.E b.e b.d (classBasis b.d b.D a) k ∈ theory M x
  let φ := presentationFound (Syn.shift b.E) (Syn.shift b.e) (Syn.shift b.d)
    (classBasis (Syn.shift b.d) (Syn.shift b.D) (var 0)) (Syn.shift k)
  refine class_presentation h.ord c on (h.address_induction desc hv wide (P := P)
    (φ := φ) (lt_QF _ _) ?_ (presentation_principal h.ord c) ?_ j on)
  · intro a
    simp only [φ,P,subst_presentationFound,subst_classBasis,Syn.subst_var,Syn.inst_zero,
      Syn.subst_inst_shift]
  · intro t a ht ha prior
    obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
    have rev := ipra_fact [ord := h.ord,pair] => kernelPair_swap ord.andE₁.andE₁ pair
    exact presentation_step h.ord c rev ha prior

#print axioms Valid.presentations

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
