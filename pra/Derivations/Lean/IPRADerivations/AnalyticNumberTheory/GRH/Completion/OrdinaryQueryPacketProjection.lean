import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryProjectedIndex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryResponseLists

/-! # The marked projection in both coordinates of the reference matrix

The coefficient column already includes the group order. In each
rational coordinate, apply that factor once to the projected table
of observations. -/

set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 86000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalProjectedEnergy.Regular (scaledPair scaled_pair_congr)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell)
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (rankCount)
open PrincipalSlots (groupSize liftBody unitRow)
open TerminalCoefficientColumn (classValue supportValue supportArgs directValue)

def projectedPair (W : PTm 3) (b x B h s d l a : PTm 1) :=
  let value := fun v => cell (projectedLift v b x h B d a) s l
  scaledPair (groupSize x) (value (fstT W)) (value (sndT W))

section

variable {M : PRAModel} {z : M.V} {b x h s k j r d l m i : PTm 1}

theorem dominatesAt.class_sum_projected (hx : dominatesAt M z x)
    (hh : lt h (rowCount b x) ∈ theory M z) (hs : lt s (groupSize x) ∈ theory M z)
    (hl : lt l d ∈ theory M z) (W : PTm 3) (B a : PTm 1) :
    (classSum W b x B h s l a ≐ projectedPair W b x B h s d l a) ∈ theory M z := by
  ipra_derive [u := hx.projected_lift_at hh hs hl (fstT W) B a,
    v := hx.projected_lift_at hh hs hl (sndT W) B a]
  exact scaled_pair_congr (groupSize x) u.eqSymm v.eqSymm

theorem dominatesAt.selected_class_projection (hx : dominatesAt M z x) (B L A S X : PTm 1)
    (hi : lt i m ∈ theory M z) (hh : lt h (rowCount b x) ∈ theory M z)
    (hl : lt l d ∈ theory M z) (hr : le r k ∈ theory M z) (hj : lt j r ∈ theory M z)
    (hs : lt (entry L j) (groupSize x) ∈ theory M z) :
    let P := classPackets b x B L A S m k r
    let a := supportArgs (entry A j) (cell S h j) m i X
    (classValue P m i (rowCount b x) d k (groupSize x) X r h l j ≐
      projectedPair supportValue b x B h (entry L j) d l a) ∈ theory M z := by
  intro P a
  ipra_derive [u := selected_class_sum B L A S X hi hh hl hr hj,
    v := hx.class_sum_projected hh hs hl supportValue B a]
  exact u.eqTrans v

theorem dominatesAt.direct_class_projection (hx : dominatesAt M z x) (B L A S X : PTm 1)
    (hi : lt i m ∈ theory M z) (hh : lt h (rowCount b x) ∈ theory M z)
    (hl : lt l d ∈ theory M z) (hj : lt j k ∈ theory M z) (hr : le r j ∈ theory M z)
    (hs : lt (entry L j) (groupSize x) ∈ theory M z) :
    let P := classPackets b x B L A S m k r
    (classValue P m i (rowCount b x) d k (groupSize x) X r h l j ≐
      projectedPair directValue b x B h (entry L j) d l (pairT (entry A j) (pairT m i))) ∈
        theory M z := by
  ipra_derive [u := direct_class_sum B L A S X hi hh hl hj hr,
    v := hx.class_sum_projected hh hs hl directValue B (pairT (entry A j) (pairT m i))]
  exact u.eqTrans v

end

section

variable {M : PRAModel} {z : M.V} {b x j r i l : PTm 1}
  (hi : dominatesAt M z x)
  (complete : Simultaneous M z (rankComparison codeRows codeIndex)
    (inst1 (rankCount cutoffCoordinate) x) b x)
  (hj : lt j (rowCount b x) ∈ theory M z) (hr : lt r (rowCount b x) ∈ theory M z)
  (g : lt i (groupSize x) ∈ theory M z) (h : lt l (groupSize x) ∈ theory M z)
  (hit : (inst2 (liftBody b x j b (unitRow x)) i (var 0) ≐
    inst2 (liftBody b x r b (unitRow x)) l (var 0)) ∈ theory M z)

include hi complete hj hr g h hit

theorem dominatesAt.class_sum_agree (W : PTm 3) (k a : PTm 1) :
    (classSum W b x b j i k a ≐ classSum W b x b r l k a) ∈ theory M z := by
  ipra_derive [p := hi.projected_sum_agree complete hj hr g h hit (fstT W) k a,
    q := hi.projected_sum_agree complete hj hr g h hit (sndT W) k a]
  exact scaled_pair_congr (groupSize x) p q

end

#print axioms dominatesAt.class_sum_agree
#print axioms dominatesAt.class_sum_projected
#print axioms dominatesAt.selected_class_projection
#print axioms dominatesAt.direct_class_projection

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
