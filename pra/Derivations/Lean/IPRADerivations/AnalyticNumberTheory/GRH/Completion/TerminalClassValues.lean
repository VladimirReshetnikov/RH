import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalClassResponses
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientReference

/-! # Reference entries from tables of class observations

A selected label chooses its entire support matrix. A direct label
chooses an observation row. In either case only the response list
needs to be specified, with no hypothesis on the resulting sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell labelRows subst_cell)
open TerminalGeneratorProjection (subst_target)

variable {M : PRAModel} {z : M.V} {h u j b i m r d l : PTm 1}

theorem selected_class (c F : PTm 2) (A R S N y w X : PTm 1)
    (hi : lt i m ∈ theory M z) (hh : lt h u ∈ theory M z) (hl : lt l d ∈ theory M z)
    (hr : le r b ∈ theory M z) (hj : lt j r ∈ theory M z)
    (e : (cell R h j ≐ labelRows F N y A) ∈ theory M z) :
    let P := packets c R S m N w u b r
    let a := supportArgs A (cell S h j) m i X
    (classValue P m i u d b N X r h l j ≐ labelPair c F supportValue N y w l a) ∈ theory M z := by
  intro P a
  refine selected_value c F supportValue R S N y w l a X hi hh hl hr hj ?_
  intro t ht
  ipra_derive [e,ht]
  ipra_rw [e] using [TerminalGeneratorTranslate.subst_sum,subst_packet]
  exact selected_read c F A (cell S h j) m i y w l X ht

theorem direct_class (c F : PTm 2) (A R S N y w X : PTm 1)
    (hi : lt i m ∈ theory M z) (hh : lt h u ∈ theory M z) (hl : lt l d ∈ theory M z)
    (hj : lt j b ∈ theory M z) (hr : le r j ∈ theory M z)
    (e : (cell R h j ≐ labelRows F N y A) ∈ theory M z) :
    let P := packets c R S m N w u b r
    (classValue P m i u d b N X r h l j ≐
      labelPair c F directValue N y w l (pairT A (pairT m i))) ∈ theory M z := by
  intro P
  refine direct_value c F directValue R S N y w l (pairT A (pairT m i)) X hi hh hl hj hr ?_
  intro t ht
  ipra_derive [e,ht]
  ipra_rw [e] using [subst_target,subst_cell]
  exact direct_read F A m i y l ht

#print axioms selected_class
#print axioms direct_class

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
