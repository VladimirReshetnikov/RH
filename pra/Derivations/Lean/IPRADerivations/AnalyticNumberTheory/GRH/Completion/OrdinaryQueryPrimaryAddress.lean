import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAuxiliaryPivots

/-! # Addresses of the primary responses

An installed pivot changes the translation and the address dictionary
only after the primary columns. On the prefix both programs look up
the same row of the original list and use the same coordinate. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 50000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous (move_congr)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.Foundations.SequenceRowMajor (prefixAddresses prefixAddress_at indicatorRows_prefix)
open LeanProofs.IPRA.Foundations.Table (cell)
open OrdinaryInvolutionQueryRule (Request)
open PrincipalSlots (groupSize)
open TerminalThetaPolynomial (response)
open TerminalTraceGram renaming Data → TraceData

variable {M : PRAModel} {z : M.V} {b h k j r t a l : PTm 1}

theorem primary_address (L V N X : PTm 1)
    (hx : dominatesAt M z (var 0)) (cover : LiftCovered M z b (var 0))
    (hh : lt h (rowCount b (var 0)) ∈ theory M z) (hj : lt j k ∈ theory M z)
    (sel : lt j r ∈ theory M z) (hs : lt (entry L j) (groupSize (var 0)) ∈ theory M z)
    (ht : lt t (groupSize (var 0)) ∈ theory M z) (ha : lt a X ∈ theory M z)
    (hl : lt l N ∈ theory M z) :
    let U := prefixAddresses V r (liftCount b (var 0)) X N
    let P := responseAddresses b (var 0) b L U k
    let c := responseClass b (var 0) b L h j t
    (cell (response (cell P h j) t) a l ≐ entry (entry (entry V j) c) a * N + l) ∈ theory M z := by
  intro U P c
  ipra_derive [sel,ha,hl,hc := hx.response_class_lt cover hh hs ht,
    e := hx.response_address_selected b L U a l hh hj hs ht]
  exact e.eqTrans (prefixAddress_at V r _ X N j c a l sel hc ha hl)

variable (u : ColumnChoices) (q : Request) (A B v m : PTm 1) (d : TraceData 1)

theorem pivot_address (y : PoolSide) (hx : dominatesAt M z (var 0))
    (cover : LiftCovered M z b (var 0)) (hh : lt h (rowCount b (var 0)) ∈ theory M z)
    (hv : lt j v ∈ theory M z) (hj : lt j d.columns ∈ theory M z) (sel : lt j r ∈ theory M z)
    (ht : lt t (groupSize (var 0)) ∈ theory M z) (ha : lt a d.support ∈ theory M z)
    (hl : lt l d.coordinates ∈ theory M z) :
    let p := u.pivots q b A B v m r
    let Y := p.install q b r d y
    let c := responseClass b (var 0) b (u.translations d.columns) h j t
    (cell (response (cell Y.responses h j) t) a l ≐
      entry (entry (entry u.addresses j) c) a * d.coordinates + l) ∈ theory M z := by
  intro p Y c
  let V := p.addressRows b r d.columns d.coordinates (length y.values)
  let L := p.translations d.columns
  have read := primary_address L V d.coordinates d.support hx cover hh hj sel
    (p.translation_lt hx hj) ht ha hl
  ipra_derive [hv,hj,sel,read]
  have shift := u.pivot_prefix q b A B v m r hv hj sel
  have eq : _ ⊢[PRAAx] responseClass b (var 0) b L h j t ≐ c :=
    congrInst2 _ (move_congr false _ _ _ _ t shift) (.eqRefl _)
  have row := indicatorRows_prefix p.addresses p.classes r d.columns (liftCount b (var 0))
    d.coordinates (length y.values) j hj sel
  exact read.eqTrans (congrAdd (congrMul (entry_congr (entry_congr row eq) (.eqRefl _)) (.eqRefl _))
    (.eqRefl _))

#print axioms primary_address
#print axioms pivot_address

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.TranslatedTable.ColumnChoices
