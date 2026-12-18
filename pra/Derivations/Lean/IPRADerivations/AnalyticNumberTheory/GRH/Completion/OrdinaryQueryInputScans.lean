import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianAmbientScans
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAmbientSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBesselPairs

/-! # Three keyed approximations at an ordinary query

Estimate both sampled differences and the full compression family on
the same normalized input table, before clearing the local denominators.
The translation tests still require the unitary entries and the
comparison on retained multipliers. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open GaussianMatrixEnergy (KeyedTerms KeyedScans OrbitScans)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalMatrixAlgebra (identityMat)
open RationalProjectedEnergy.Regular (Span pointAction)
open TerminalJoinNearBound (base)

structure InputScans where
  bound : Bool → PTm 1
  terms : Bool → KeyedTerms 1
  pairs : Bool → KeyedScans 1
  orbit : OrbitScans 1

variable (u : GaussianWitness) (r : Request) (a : InputScans)

def scanTests :=
  let e := querySpan r u.data.projection.span
  let W := Span.normalizedSource u.data.projection.scale u.W e.N u.s
  let T := identityModels u.reference u.models
  let t := identityArgs r u.data u.clock u.s u.args
  let b := base r.movingInputs cutoffCoordinate (movingOrder r.tailOrder)
  let test := fun i => keyedLevel r u.data W u.s T t i (a.bound i) (a.terms i) (a.pairs i)
  test true ⋏ test false ⋏ a.orbit.tests (pointAction (Simultaneous.permutation true))
    (identityMat e.N) W e.N e.N u.s b (pairT e.N e.args)

theorem moments_of_scans (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (h : [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.scanTests r a) :
    [r.supplyGuard r.tailOrder] ⊢[PRAAx] u.inputMoments r := by
  dsimp only [scanTests] at h
  ipra_rcases h as ⟨left,right,orbit⟩
  have src := r.supply_sources r.tailOrder
  have b := SpreadBesselCofinal.base _ _ _ src.andE₁ src.andE₂ (r.supply_large r.tailOrder)
  exact .andI (translations_of_scans r u.data _ _ _ _ true _ _ _ hN left)
    (.andI (translations_of_scans r u.data _ _ _ _ false _ _ _ hN right)
      (a.orbit.ambient (le_trans (by ipra_le!) b.andE₁) orbit))

#print axioms moments_of_scans

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
