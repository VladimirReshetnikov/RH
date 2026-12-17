import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexWitness
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryScalarModels

/-! # Two ways to use the orbit test for ordinary RH

A pair of explicit witnesses under the supply guard suffices. Alternatively
the matrices, frame and scale may depend on the generated model and point.
In the latter case domination supplies the guard and the scalar compactness
argument extracts the two eventual estimates. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open ScalarElevenCofinal (scalarAtCutoff11)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (prepend)

def orbitCheck (r : Request) (w : OrbitWitness) :=
  w.checks r.movingInputs (movingOrder r.tailOrder) (fieldDiscriminant r.movingInputs)

theorem orbit_estimate (r : Request) (w : OrbitWitness)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r w ⟶
      (le one w.M ⋏ scalarAtCutoff11 r.movingInputs (movingOrder r.tailOrder) w.M) := by
  have right : r.movingInputs.rightModulus = one := by
    simp only [Request.movingInputs,NearRowsBlockGrid.liftInputs,Request.queryPairedSource,
      NearRowsBlockGrid.lift,SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  have bounds := field_of_supply r r.tailOrder hN
  apply Prf.impI
  exact w.scalar _ _ _ (query_modulus r) right (r.supply_sources r.tailOrder).wk
    Prf.hyp1.andE₂.andE₂ Prf.hyp1.andE₂.andE₁
    (.andI bounds.andE₁.wk bounds.andE₂.andE₁.wk) Prf.hyp0

def suppliedOrbit (y : PTm 1) (w : OrbitWitness) : Prop :=
  let r := (supplied y).actual cutoff y
  [r.supplyGuard r.tailOrder] ⊢[PRAAx] orbitCheck r w

theorem rh_of_supplied_orbits (a b : OrbitWitness)
    (first : suppliedOrbit cutoff a) (second : suppliedOrbit (two*cutoff) b) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_supplied a.M b.M
    ((orbit_estimate ((supplied cutoff).actual cutoff cutoff) a (le_add_left _ _)).impE first)
    ((orbit_estimate ((supplied (two*cutoff)).actual cutoff (two*cutoff)) b (le_add_left _ _)).impE second)

def orbitModels (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ w : OrbitWitness, orbitCheck r w ∈ theory M x

theorem scalar_of_orbit_models (y : PTm 1) (h : orbitModels y) : scalarModels y := by
  intro M x gen dom _
  let r := (ordinary y).actual cutoff y
  obtain ⟨w,ok⟩ := h M x gen dom
  have use := prepend ok (prepend (dom.ordinary_supply y) (by simp [Uses] : Uses (theory M x) []))
  have pair := (orbit_estimate r w (le_add_left _ _)).wk.impE (TerminalRateAccount.item use 0)
  exact ⟨w.M,close (maximal M x) use pair.andE₁,close (maximal M x) use pair.andE₂⟩

theorem rh_of_orbit_models (first : orbitModels cutoff) (second : orbitModels (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_scalar_models (scalar_of_orbit_models _ first) (scalar_of_orbit_models _ second)

#print axioms orbit_estimate
#print axioms rh_of_supplied_orbits
#print axioms scalar_of_orbit_models
#print axioms rh_of_orbit_models

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
