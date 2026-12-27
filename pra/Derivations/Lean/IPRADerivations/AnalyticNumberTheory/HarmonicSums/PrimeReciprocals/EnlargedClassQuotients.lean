import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassResidueTag
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.EnlargedOrderPullbackAndRepresentedQuotients

/-! # Class quotients of a trace order from its computed maximal order -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2100000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Analysis.RationalMetricGraph (TraceOrder)
open LeanProofs.IPRA.Analysis.RationalMetricGraph.TraceOrder (IndexData)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
  (traceToOrderProgram traceToOrderProgram_mem_orderData)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (Supported)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {k r : PTm 1} {F : PTm 2}

theorem OrderProgram.classes_congruence (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (k : PTm 1) : p.classes.ProductCongruence M x k := by
  intro a u v _ hu hv e
  have same := (OrderProgram.class_eq_iff (p := p) ord hu hv).mp e
  exact p.classes.label_congr (p.times_congr k (of_derivation .nil (.eqRefl a)) same)

theorem OrderProgram.values_congruence (ord : orderData p.E p.e p.d p.D ∈ theory M x)
    (pres : ClassPresentations M x p.E p.e p.d p.D k)
    (tag : ClassImage.TagCongruence M x p.E p.e p.d p.D k F) :
    (p.values F).ProductCongruence M x k := by
  intro a u v ha hu hv e
  have same := (OrderProgram.values_eq (p := p) ord F hu hv).mp e
  exact (OrderProgram.values_eq (p := p) ord F
    (pres.active ord ha hu) (pres.active ord ha hv)).mpr (tag ha hu hv same)

variable {A : TraceOrder 1} {c : PTm 1}

/-- The full class group needs no auxiliary choice of a modulus or a character. -/
theorem TraceOrder.represented_enlarged
    (h : Supported (theory M x) (fun Γ => IndexData Γ A c)) :
    A.representedQuotient c (traceToOrderProgram A c).enlarged.classNumber M x := by
  let p := traceToOrderProgram A c
  have ord := traceToOrderProgram_mem_orderData h
  exact TraceOrder.representedQuotient_of_enlargedClassImage A c h p.enlarged.classes
    rfl rfl rfl rfl (OrderProgram.enlarged_presentations (p := p) ord)
    (OrderProgram.classes_congruence (p := p.enlarged) (OrderProgram.enlarged_maximal ord).data _)

theorem TraceOrder.enlarged_classNumber_dvd
    (h : Supported (theory M x) (fun Γ => IndexData Γ A c)) :
    dvd (traceToOrderProgram A c).enlarged.classNumber (A.indexOrder c) ∈ theory M x := by
  obtain ⟨_,uses,data⟩ := h.obtain_context
  exact data.represented_dvd uses (TraceOrder.represented_enlarged h)

/-- Use the same modulus for the tag law and the ideal presentations. -/
theorem TraceOrder.represented_enlarged_values
    (h : Supported (theory M x) (fun Γ => IndexData Γ A c)) (hr : le one r ∈ theory M x)
    (tag : let b := (traceToOrderProgram A c).enlarged
           ClassImage.TagCongruence M x b.E b.e b.d b.D (r * classDenominator b.d b.D) F) :
    A.representedQuotient c ((traceToOrderProgram A c).enlarged.values F).card M x := by
  let p := traceToOrderProgram A c
  have ord := traceToOrderProgram_mem_orderData h
  have pres := OrderProgram.enlarged_multiple (p := p) ord hr
  exact TraceOrder.representedQuotient_of_enlargedClassImage A c h (p.enlarged.values F)
    rfl rfl rfl rfl pres
    (OrderProgram.values_congruence (p := p.enlarged) (OrderProgram.enlarged_maximal ord).data pres tag)

theorem TraceOrder.represented_enlarged_residue
    (h : Supported (theory M x) (fun Γ => IndexData Γ A c)) (hr : le one r ∈ theory M x)
    (t : let b := (traceToOrderProgram A c).enlarged
         NormTag M x b.E b.d r F) :
    let b := (traceToOrderProgram A c).enlarged
    let k := r * classDenominator b.d b.D
    A.representedQuotient c (b.values (classResidueTag b.E b.e b.d b.D k F)).card M x := by
  let p := traceToOrderProgram A c
  have ord := traceToOrderProgram_mem_orderData h
  exact TraceOrder.represented_enlarged_values h hr
    (t.congruence (OrderProgram.enlarged_multiple (p := p) ord hr)
      (OrderProgram.enlarged_maximal (p := p) ord).data
      (of_derivation .nil (dvd_of_multiple (.eqRefl _))))

#print axioms OrderProgram.classes_congruence
#print axioms OrderProgram.values_congruence
#print axioms TraceOrder.represented_enlarged
#print axioms TraceOrder.enlarged_classNumber_dvd
#print axioms TraceOrder.represented_enlarged_values
#print axioms TraceOrder.represented_enlarged_residue

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
