import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLiftAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryRightEquivalence

/-! # Equality of lift indices after a common right translation

A complete list turns equality of the computed indices back into
equivalence. Transport the equivalence, then read off the new indices. -/

set_option autoImplicit false
set_option maxHeartbeats 6600000
set_option maxRecDepth 85000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (codeRows codeIndex twoPrimeRows)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover (Simultaneous)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryMovingTrace (rankCount)
open PrincipalSlots (second groupSize productIndex unitRow liftRows liftEquivalent
  liftBody liftBody_point)

variable {M : PRAModel} {z : M.V} {b x j i l k w : PTm 1}

theorem dominatesAt.lift_body_iff (hi : dominatesAt M z x)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt l (groupSize x) ∈ theory M z)
    (aux : auxiliaryPoint twoPrimeRows x (inst1 second x) w ∈ theory M z) :
    (inst2 (liftBody b x j b w) i (var 0) ≐ inst2 (liftBody b x j b w) l (var 0)) ∈ theory M z ↔
      liftEquivalent b x j i l w ∈ theory M z := by
  rw [liftBody_point,liftBody_point]
  obtain ⟨ht,r⟩ := mem_and_iff.mp hi.lift_tag
  exact hi.rank_family.rank_lookup_iff (L := liftRows) complete ht r
    (hi.lift_point hr (hi.group_point g) aux) (hi.lift_point hr (hi.group_point h) aux)

theorem dominatesAt.lift_equal_across {r : PTm 1} (hi : dominatesAt M z x)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (hj : lt j (rowCount b x) ∈ theory M z) (hr : lt r (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt l (groupSize x) ∈ theory M z)
    (hk : lt k (groupSize x) ∈ theory M z)
    (eq : (inst2 (liftBody b x j b (unitRow x)) i (var 0) ≐
      inst2 (liftBody b x r b (unitRow x)) l (var 0)) ∈ theory M z) :
    (inst2 (liftBody b x j b (unitRow x)) (productIndex x i k) (var 0) ≐
      inst2 (liftBody b x r b (unitRow x)) (productIndex x l k) (var 0)) ∈ theory M z := by
  have v := hi.lift_agree_right complete hj hr g h hk eq
  ipra_derive [v,a := hi.lift_body_product hj g hk b,d := hi.lift_body_product hr h hk b]
  exact a.eqTrans (v.eqTrans d.eqSymm)

theorem dominatesAt.lift_equal_right (hi : dominatesAt M z x)
    (complete : Simultaneous M z (rankComparison codeRows codeIndex)
      (inst1 (rankCount cutoffCoordinate) x) b x)
    (hr : lt j (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt l (groupSize x) ∈ theory M z)
    (hk : lt k (groupSize x) ∈ theory M z)
    (eq : let a := liftBody b x j b (unitRow x)
          (inst2 a i (var 0) ≐ inst2 a l (var 0)) ∈ theory M z) :
    let a := liftBody b x j b (unitRow x)
    (inst2 a (productIndex x i k) (var 0) ≐ inst2 a (productIndex x l k) (var 0)) ∈ theory M z :=
  hi.lift_equal_across complete hr hr g h hk eq

#print axioms dominatesAt.lift_equal_across
#print axioms dominatesAt.lift_body_iff
#print axioms dominatesAt.lift_equal_right

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
