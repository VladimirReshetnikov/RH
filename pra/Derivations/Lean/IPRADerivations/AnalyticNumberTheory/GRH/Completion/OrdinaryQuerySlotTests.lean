import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySlotFamilies

/-! # Uniform tests for the two selected residue tables

The query fixes the two cyclic tables and the common conjugate
factor. The label and the final two-entry row are quantified inside
the certificate, so they can be supplied after substitution. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 76000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation pull pull_bounds)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open FinalLevelPlaceCount (fullCount)
open ModularArithmetic.Jacobi (normTests subst_normTests normSlotRow)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (atLevel inst1_E inst1_C inst1_dimension movingFactor splitAtLevel)
open PrimeRemainderAdmissibleConductor (conductor)
open TerminalLiftLevel (generator slotStep selected_slot_tests at_principal_pair)

namespace PrincipalSlots

def modulus := conductor (num 18480) cutoffCoordinate
def table (p : PTm 1) := splitAtLevel p (slotStep p cutoffCoordinate) cutoffCoordinate
def conjugate :=
  let s := rankRequest.movingInputs
  let π := generator s cutoffCoordinate (movingOrder rankRequest.tailOrder)
  (movingFactor s.twist cutoffCoordinate π).bar

def residueRow (p x K j : PTm 1) :=
  normSlotRow (inst1 modulus x) (inst1 (table p) x) (inst1 places x) K two (inst1 conjugate x) j

def tests (p x : PTm 1) :=
  let W := inst1 cutoffCoordinate x
  let U := atLevel (inst1 rankRequest.movingInputs.twist x) W
  normTests (inst1 p x) U.E U.C (two*fullCount (num 18480) W) (inst1 places x)
    (inst1 (input p) x) (inst1 modulus x) (inst1 (table p) x) two (inst1 conjugate x)

theorem selected_tests :
    let U := atLevel rankRequest.movingInputs.twist cutoffCoordinate
    let atPrime := fun p => normTests p U.E U.C (two*places) places (input p)
      modulus (table p) two conjugate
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
  exact .andI (selected_slot_tests s X j one J (query_modulus q) (query_twist_residue q hN).wk cert pair.andE₁)
    (selected_slot_tests s X j one J (query_modulus q) (query_twist_residue q hN).wk cert pair.andE₂)

end PrincipalSlots

open PrincipalSlots (tests first second)

variable {M : PRAModel} {z : M.V} {x : PTm 1}

theorem dominatesAt.slot_tests (hi : dominatesAt M z x) :
    (tests first x ⋏ tests second x) ∈ theory M z := by
  have dom : dominates M (M.tm.eval x ![z]) := (pull_bounds M z x cutoffCoordinate queryBound).mp hi
  have supply := (pull M z x (rankRequest.supplyGuard rankRequest.tailOrder)).mpr
    (dom.ordinary_supply RHEndpointUnit.cutoff)
  have f := of_derivation (ipra_uses [supply]) (PrincipalSlots.selected_tests.subst ![x])
  dsimp only at f
  rw [Fm.subst_and,subst_normTests,subst_normTests] at f
  simp only [two,one,PTm.subst_succ,PTm.subst_zero] at f
  dsimp only [tests]
  rw [← inst1_E,← inst1_C,← inst1_dimension]
  exact f

#print axioms PrincipalSlots.selected_tests
#print axioms dominatesAt.slot_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
