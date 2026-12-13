import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDeterminant

/-! A finite disjunction of determinant tests may be proved directly in iPRA.
Each branch can use its own scale, repetition count and norm correction.
The explicit threshold absorbs both the prime supply and the extra query bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open ScalarElevenCofinal (near_bound_of_scalar11)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

structure DeterminantCase where
  scale : PTm 1
  repetitions : PTm 1
  witness : DeterminantWitness

def DeterminantCase.bound (c : DeterminantCase) (r : Request) (t : PTm 1) :=
  le one c.scale ⋏ le one c.repetitions ⋏ c.witness.claim r t c.scale c.repetitions

def determinantCover (r : Request) (t : PTm 1) : List DeterminantCase → Fm PTm 1
  | [] => Fm.bot
  | c :: cs => c.bound r t ⋎ determinantCover r t cs

theorem near_of_determinant_cover (r : Request) (t : PTm 1) (cs : List DeterminantCase)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (guard : Γ ⊢[PRAAx] r.supplyGuard t)
    (cases : Γ ⊢[PRAAx] determinantCover r t cs) :
    Γ ⊢[PRAAx] TerminalContext.nearRow r.movingInputs (movingOrder t) := by
  induction cs generalizing Γ with
  | nil => exact .botE _ cases
  | cons c cs ih =>
    rw [determinantCover] at cases
    ipra_cases cases as [paid, rest] with [guard]
    · unfold DeterminantCase.bound at paid
      ipra_rcases paid as ⟨pos,rep,test⟩
      have src := (r.supply_sources t).impI.ofNil.impE guard
      have large := (r.supply_large t).impI.ofNil.impE guard
      have rule := c.witness.scalar r t c.scale c.repetitions hN
      have scalar := (((rule.impI.impI.impI.impI.ofNil.impE guard).impE pos).impE rep).impE test
      exact near_bound_of_scalar11 r.movingInputs cutoffCoordinate (movingOrder t) c.scale
        src.andE₁ src.andE₂ large pos scalar
    · exact ih guard rest

def determinantCases (y K : PTm 1) (cs : List DeterminantCase) : Prop :=
  let r := (ordinary y).actual cutoff y
  [r.supplyGuard r.tailOrder, le (queryBound K) cutoffCoordinate] ⊢[PRAAx]
    determinantCover r r.tailOrder cs

def determinantFloor (y K : PTm 1) :=
  let r := (ordinary y).actual cutoff y
  RHContourQuery.lift (r.supplyFloor r.tailOrder) + K

theorem eventual_of_determinant_cases (y K : PTm 1) (cs : List DeterminantCase)
    (proof : determinantCases y K cs) : eventualNear y (determinantFloor y K) := by
  let r := (ordinary y).actual cutoff y
  let t := r.tailOrder
  let A := RHContourQuery.lift (r.supplyFloor t)
  let Δ := [r.cofinalGuard t, le (queryBound (A + K)) cutoffCoordinate]
  have high : Δ ⊢[PRAAx] le (queryBound A + queryBound K) cutoffCoordinate := by
    have h : Δ ⊢[PRAAx] le (queryBound (A + K)) cutoffCoordinate := Prf.hyp1
    simpa only [queryBound,scalarAt,PTm.subst_add] using h
  have guard : Δ ⊢[PRAAx] r.supplyGuard t := by
    refine .andI .hyp0 (.andI (selected_query r (le_add_left _ _)).andE₂.andE₂.ofNil ?_)
    rw [← r.supply_lift t]
    exact le_trans (le_add_right _ _) high
  have extra := le_trans (le_add_left _ _) high
  exact near_of_determinant_cover r t cs (le_add_left _ _) guard
    (((Prf.impI proof).impI.ofNil.impE extra).impE guard)

theorem rh_of_determinant_cases {K L : PTm 1} {cs ds : List DeterminantCase}
    (first : determinantCases cutoff K cs) (second : determinantCases (two*cutoff) L ds) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_eventual_rows ⟨_,eventual_of_determinant_cases _ _ _ first⟩
    ⟨_,eventual_of_determinant_cases _ _ _ second⟩

#print axioms near_of_determinant_cover
#print axioms eventual_of_determinant_cases
#print axioms rh_of_determinant_cases

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
