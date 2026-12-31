import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySlotProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiNormComparison

/-! # Integral inverses for the two tables of unit labels

The two inverse programs are fixed before the choice of group
indices. The first uses the step at the first prime, the second
uses the step at the second prime. -/

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 76000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation pull pull_bounds)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open ModularArithmetic.Jacobi (tensorInverse lookupData subst_lookupData lookup_data)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open OrdinaryMovingTrace (moving_selection inst1_dimension)
open OrdinaryTraceExtension (cyclicData)
open OrdinaryTraceOrder (binaryIndex ternaryIndex)
open TerminalLiftLevel (slotStep atPrincipal at_principal_pair principal_step)

namespace PrincipalSlots

def inverseTable (p : PTm 1) :=
  let X := cutoffCoordinate
  let G := (cyclicData (binaryIndex X) (ternaryIndex X)).generator
  tensorInverse p (slotStep p X) modulus G.T places (table p) G.X two

def lookup (p x : PTm 1) :=
  lookupData (inst1 p x) (inst1 modulus x) (inst1 places x) (inst1 (table p) x) two
    (inst1 (inverseTable p) x)

theorem places_dimension (x : PTm 1) {Γ : List (Fm PTm 1)} :
    Γ ⊢[PRAAx] inst1 places x * two ≐ degree x := by
  unfold degree
  rw [← inst1_dimension]
  simp only [inst1,places,PTm.subst_mul,two,one,PTm.subst_succ,PTm.subst_zero]
  exact mul_comm _ _

theorem selected_lookups :
    let atPrime := fun p => lookupData p modulus places (table p) two (inverseTable p)
    [rankRequest.supplyGuard rankRequest.tailOrder] ⊢[PRAAx] atPrime first ⋏ atPrime second := by
  let q := rankRequest
  let s := q.movingInputs
  let t := q.tailOrder
  let X := cutoffCoordinate
  let j := movingOrder t
  let J := fieldDiscriminant s
  let Δ := [q.supplyGuard t]
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have cert := prime_of_supply q t one hN
  have res : Δ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239 := (query_twist_residue q hN).wk
  have pair := at_principal_pair s X j one J res cert
  have atP {p : PTm 1} (a : Δ ⊢[PRAAx] atPrincipal s X j p) :
      Δ ⊢[PRAAx] lookupData p modulus places (table p) two (inverseTable p) := by
    have level := principal_step s X j (query_modulus q) a
    exact lookup_data (moving_selection X a.andE₁ level.andE₁ level.andE₂ res)
  exact .andI (atP pair.andE₁) (atP pair.andE₂)

end PrincipalSlots

variable {M : PRAModel} {z : M.V} {x : PTm 1}

theorem dominatesAt.slot_lookups (hi : dominatesAt M z x) :
    (PrincipalSlots.lookup PrincipalSlots.first x ⋏ PrincipalSlots.lookup PrincipalSlots.second x)
      ∈ theory M z := by
  have dom : dominates M (M.tm.eval x ![z]) := (pull_bounds M z x cutoffCoordinate queryBound).mp hi
  have supply := (pull M z x (rankRequest.supplyGuard rankRequest.tailOrder)).mpr
    (dom.ordinary_supply RHEndpointUnit.cutoff)
  have f := of_derivation (ipra_uses [supply]) (PrincipalSlots.selected_lookups.subst ![x])
  dsimp only at f
  rw [Fm.subst_and,subst_lookupData,subst_lookupData] at f
  simp only [two,one,PTm.subst_succ,PTm.subst_zero] at f
  exact f

#print axioms PrincipalSlots.places_dimension
#print axioms PrincipalSlots.selected_lookups
#print axioms dominatesAt.slot_lookups

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
