import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftRange
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryResponseLists
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaPolynomial

/-! # Polynomial addresses indexed by the final lift classes

Column j chooses a group shift L[j] and a list V[j] indexed by lift
classes. For a selected column the item at a class is a matrix of
addresses, while for a direct column it is a single row. The polynomial
sampler reads both from the first field of its input packet. -/

set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 92000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell table table_lookup label_row_at)
open PrincipalSlots (groupSize groupRow liftBody productIndex unitRow)
open TerminalThetaPolynomial (response)

private def addressBody : PTm 3 := pairT (cell (var 2) (var 0) (var 1)) zero

def responseAddresses (b x B L V k : PTm 1) :=
  table addressBody (rowCount b x) k (responseLists b x B L V k)

def responseClass (b x B L h j τ : PTm 1) :=
  inst2 (liftBody b x h B (unitRow x)) (productIndex x τ (entry L j)) (var 0)

variable {M : PRAModel} {z : M.V} {b x h k j τ : PTm 1}

theorem dominatesAt.response_class_lt (hx : dominatesAt M z x) (cover : LiftCovered M z b x)
    {L : PTm 1} (hh : lt h (rowCount b x) ∈ theory M z)
    (hj : lt (entry L j) (groupSize x) ∈ theory M z) (ht : lt τ (groupSize x) ∈ theory M z) :
    lt (responseClass b x b L h j τ) (liftCount b x) ∈ theory M z :=
  cover.index_lt hh (hx.group_product ht hj)

theorem response_addresses_at (B L V : PTm 1)
    (hh : lt h (rowCount b x) ∈ theory M z) (hj : lt j k ∈ theory M z) :
    (fstT (cell (responseAddresses b x B L V k) h j) ≐
      cell (responseLists b x B L V k) h j) ∈ theory M z := by
  ipra_derive [hh,hj]
  have e := table_lookup addressBody _ _ (responseLists b x B L V k) _ _ hh hj
  simp only [addressBody,subst_pairT,subst_cell,PTm.subst_zero,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at e
  exact e.fstE

theorem response_index (B L V : PTm 1)
    (hh : lt h (rowCount b x) ∈ theory M z) (hj : lt j k ∈ theory M z)
    (ht : lt τ (groupSize x) ∈ theory M z) :
    let F := liftBody b x h B (groupRow x (entry L j))
    (response (cell (responseAddresses b x B L V k) h j) τ ≐
      entry (entry V j) (inst2 F τ (var 0))) ∈ theory M z := by
  intro F
  ipra_derive [e := response_addresses_at B L V hh hj,r := response_list_at B L V hh hj,ht]
  exact (entry_congr (e.eqTrans r) (.eqRefl τ)).eqTrans (label_row_at F (var 0) (entry V j) ht)

theorem dominatesAt.response_product (hx : dominatesAt M z x) (B L V : PTm 1)
    (hh : lt h (rowCount b x) ∈ theory M z) (hj : lt j k ∈ theory M z)
    (hs : lt (entry L j) (groupSize x) ∈ theory M z) (ht : lt τ (groupSize x) ∈ theory M z) :
    (response (cell (responseAddresses b x B L V k) h j) τ ≐
      entry (entry V j) (responseClass b x B L h j τ)) ∈ theory M z := by
  ipra_derive [e := response_index B L V hh hj ht,p := hx.lift_body_product hh ht hs B]
  exact e.eqTrans (entry_congr (.eqRefl _) p.eqSymm)

theorem dominatesAt.response_address_selected (hx : dominatesAt M z x) (B L V u l : PTm 1)
    (hh : lt h (rowCount b x) ∈ theory M z) (hj : lt j k ∈ theory M z)
    (hs : lt (entry L j) (groupSize x) ∈ theory M z) (ht : lt τ (groupSize x) ∈ theory M z) :
    (cell (response (cell (responseAddresses b x B L V k) h j) τ) u l ≐
      cell (entry (entry V j) (responseClass b x B L h j τ)) u l) ∈ theory M z := by
  ipra_derive [e := hx.response_product B L V hh hj hs ht]
  exact entry_congr (entry_congr e (.eqRefl u)) (.eqRefl l)

theorem dominatesAt.response_address_direct (hx : dominatesAt M z x) (B L V l : PTm 1)
    (hh : lt h (rowCount b x) ∈ theory M z) (hj : lt j k ∈ theory M z)
    (hs : lt (entry L j) (groupSize x) ∈ theory M z) (ht : lt τ (groupSize x) ∈ theory M z) :
    (cell (fstT (cell (responseAddresses b x B L V k) h j)) τ l ≐
      entry (entry (entry V j) (responseClass b x B L h j τ)) l) ∈ theory M z := by
  ipra_derive [e := hx.response_product B L V hh hj hs ht]
  exact entry_congr e (.eqRefl l)

#print axioms dominatesAt.response_class_lt
#print axioms response_addresses_at
#print axioms response_index
#print axioms dominatesAt.response_product
#print axioms dominatesAt.response_address_selected
#print axioms dominatesAt.response_address_direct

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
