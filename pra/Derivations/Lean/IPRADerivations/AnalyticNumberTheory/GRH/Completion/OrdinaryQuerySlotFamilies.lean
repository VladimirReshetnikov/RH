import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySlotLifts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftSlotFamilies

/-! # The ordinary query supplies both families of projectors

The two auxiliary points depend only on the two group indices
and the query parameter. The same projector programs work for
every element of the finite group. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 76000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (twoPrimeRows)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation pull pull_bounds)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic.ColumnFrames (projectors subst_projectors)
open ModularArithmetic.Jacobi (normSlots)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (atLevel inst1_E inst1_a inst1_C inst1_dimension)
open TerminalLiftLevel (selectedInput selected_projectors at_principal_pair)

namespace PrincipalSlots

def input (p : PTm 1) :=
  selectedInput rankRequest.movingInputs cutoffCoordinate (movingOrder rankRequest.tailOrder) p

def groupRow (x i : PTm 1) :=
  assignedRow normSlots normSlots x (inst1 (input first) x) (inst1 (input second) x) i

theorem selected_families :
    let U := atLevel rankRequest.movingInputs.twist cutoffCoordinate
    let atPrime := fun p => projectors normSlots p U.E U.a U.C (two*places) places (input p)
    [rankRequest.supplyGuard rankRequest.tailOrder] ⊢[PRAAx] atPrime first ⋏ atPrime second := by
  let q := rankRequest
  let s := q.movingInputs
  let t := q.tailOrder
  let X := cutoffCoordinate
  let j := movingOrder t
  let J := fieldDiscriminant s
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have cert := prime_of_supply q t one hN
  have pair := at_principal_pair s X j one J (query_twist_residue q hN).wk cert
  exact .andI (selected_projectors s X j one J (query_modulus q) (query_twist_residue q hN).wk cert pair.andE₁)
    (selected_projectors s X j one J (query_modulus q) (query_twist_residue q hN).wk cert pair.andE₂)

end PrincipalSlots

open PrincipalSlots (input first second families groupSize groupRow)

variable {M : PRAModel} {z : M.V} {x i j b k : PTm 1}

theorem dominatesAt.slot_families (hi : dominatesAt M z x) :
    families normSlots normSlots x (inst1 (input first) x) (inst1 (input second) x) ∈ theory M z := by
  have dom : dominates M (M.tm.eval x ![z]) := (pull_bounds M z x cutoffCoordinate queryBound).mp hi
  have supply := (pull M z x (rankRequest.supplyGuard rankRequest.tailOrder)).mpr
    (dom.ordinary_supply RHEndpointUnit.cutoff)
  have f := of_derivation (ipra_uses [supply]) (PrincipalSlots.selected_families.subst ![x])
  dsimp only at f
  rw [Fm.subst_and,subst_projectors,subst_projectors] at f
  dsimp only [families]
  rw [← inst1_E,← inst1_a,← inst1_C,← inst1_dimension]
  exact f

theorem dominatesAt.group_point (hi : dominatesAt M z x) (g : lt i (groupSize x) ∈ theory M z) :
    auxiliaryPoint twoPrimeRows x (inst1 second x) (groupRow x i) ∈ theory M z :=
  hi.assigned_point hi.slot_families g

theorem dominatesAt.group_observation (hi : dominatesAt M z x)
    (hr : lt k (rowCount b x) ∈ theory M z)
    (g : lt i (groupSize x) ∈ theory M z) (h : lt j (groupSize x) ∈ theory M z) :
    observationEntries M z .lift b x (translatedEntry twoPrimeRows twoPrimeRows b x k
      (inst1 second x) (inst1 second x) (groupRow x i) (groupRow x j)) :=
  hi.assigned_observation hi.slot_families hr g h

#print axioms PrincipalSlots.selected_families
#print axioms dominatesAt.slot_families
#print axioms dominatesAt.group_point
#print axioms dominatesAt.group_observation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
