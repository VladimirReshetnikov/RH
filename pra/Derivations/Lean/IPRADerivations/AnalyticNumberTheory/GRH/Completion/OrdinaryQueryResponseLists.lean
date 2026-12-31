import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPacketRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalClassValues

/-! # All class response lists of the marked packets

For column j, the group input is L[j] and the list of class data is
A[j]. The outer index selects the last row. In group order t, the
response codes come from the class at the product t L[j]. -/

set_option autoImplicit false
set_option maxHeartbeats 5400000
set_option maxRecDepth 85000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell labelGrid label_grid_at labelRows)
open PrincipalSlots (liftGrid lift_grid_rows liftBody groupSize groupRow)
open TerminalCoefficientColumn (classValue labelPair selected_class direct_class supportValue
  supportArgs directValue)

variable {M : PRAModel} {z : M.V} {b x h k j r d l m i : PTm 1}

def responseLists (b x B L A k : PTm 1) :=
  labelGrid (liftGrid b x B) L A (rowCount b x) k (groupSize x) (var 0)

def classPackets (b x B L A S m k r : PTm 1) :=
  markedPackets x (responseLists b x B L A k) S m (rowCount b x) k r

theorem response_list_at (B L A : PTm 1)
    (hh : lt h (rowCount b x) ∈ theory M z) (hj : lt j k ∈ theory M z) :
    let F := liftBody b x h B (groupRow x (entry L j))
    (cell (responseLists b x B L A k) h j ≐
      labelRows F (groupSize x) (var 0) (entry A j)) ∈ theory M z := by
  intro F
  ipra_derive [hh,hj,e := lift_grid_rows (M := M) (z := z) b x B h (entry L j) (entry A j)]
  exact (label_grid_at (liftGrid b x B) L A (groupSize x) (var 0) hh hj).eqTrans e

open PrincipalSlots (markedWeight markedParameter)

def classSum (W : PTm 3) (b x B h s l a : PTm 1) :=
  labelPair markedWeight (liftBody b x h B (groupRow x s)) W
    (groupSize x) (var 0) (inst1 markedParameter x) l a

theorem selected_class_sum (B L A S X : PTm 1)
    (hi : lt i m ∈ theory M z) (hh : lt h (rowCount b x) ∈ theory M z)
    (hl : lt l d ∈ theory M z) (hr : le r k ∈ theory M z) (hj : lt j r ∈ theory M z) :
    let P := classPackets b x B L A S m k r
    let a := supportArgs (entry A j) (cell S h j) m i X
    (classValue P m i (rowCount b x) d k (groupSize x) X r h l j ≐
      classSum supportValue b x B h (entry L j) l a) ∈ theory M z := by
  have live := ipra_fact [hj,hr] => le_trans hj hr
  exact selected_class markedWeight (liftBody b x h B (groupRow x (entry L j))) (entry A j)
    (responseLists b x B L A k) S (groupSize x) (var 0) (inst1 markedParameter x) X
    hi hh hl hr hj (response_list_at B L A hh live)

theorem direct_class_sum (B L A S X : PTm 1)
    (hi : lt i m ∈ theory M z) (hh : lt h (rowCount b x) ∈ theory M z)
    (hl : lt l d ∈ theory M z) (hj : lt j k ∈ theory M z) (hr : le r j ∈ theory M z) :
    let P := classPackets b x B L A S m k r
    (classValue P m i (rowCount b x) d k (groupSize x) X r h l j ≐
      classSum directValue b x B h (entry L j) l (pairT (entry A j) (pairT m i))) ∈ theory M z :=
  direct_class markedWeight (liftBody b x h B (groupRow x (entry L j))) (entry A j)
    (responseLists b x B L A k) S (groupSize x) (var 0) (inst1 markedParameter x) X
    hi hh hl hj hr (response_list_at B L A hh hj)

#print axioms response_list_at
#print axioms selected_class_sum
#print axioms direct_class_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
