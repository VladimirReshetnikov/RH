import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryInfiniteRates

/-! Require the cutoff coordinate to exceed every primitive recursive term in the query coordinate. At a fixed query this includes arbitrary finite compositions of its arithmetic bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open ScalarElevenCofinal (scalarAtCutoff11 near_bound_of_scalar11)
open TerminalContext (Uses close nearRow)
open TerminalLatticeSample (Calibrated)
open TerminalModelGuard (theory maximal retained)
open TerminalModelHull (hull point generated reflect)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (Sample)
open TerminalModelNumerals (nonstandardSamples numeral_surjective)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalModelHull (truth)

variable {Γ : List (Fm PTm 1)}

def queryBound (k : PTm 1) := scalarAt k (sndT (var 0) : PTm 1)

def dominates (M : PRAModel) (x : M.V) : Prop :=
  ∀ k : PTm 1, M.tm.Holds (le (queryBound k) cutoffCoordinate) ![x]

theorem directed : TerminalHenkin.joins queryBound := by
  intro a b
  refine ⟨a+b,?_⟩
  simp only [queryBound,scalarAt,PTm.subst_add]
  exact .andI (le_add_right _ _) (le_add_left _ _)

theorem dominates.strict {M : PRAModel} {x : M.V} (h : dominates M x) (k : PTm 1) :
    M.tm.Holds (lt (queryBound k) cutoffCoordinate) ![x] := by
  have u := h (succ k)
  simp only [queryBound,scalarAt,PTm.subst_succ] at u
  exact u

theorem dominates.high {M : PRAModel} {x : M.V} (h : dominates M x) :
    M.Nonstandard (M.tm.eval cutoffCoordinate ![x]) := by
  intro k
  apply (TerminalHenkin.above _ _ _ k).mp
  simpa only [queryBound,scalarAt,PTm.subst_num] using h (num (k+1))

theorem dominates.down {M : PRAModel} {x : M.V} (h : dominates M x) :
    dominates (hull M x) (point M x) := by
  intro k
  apply (truth M x (le_QF _ _) ![point M x]).mpr
  have e : (fun i => (![point M x] i).val) = ![x] := by funext i; fin_cases i; rfl
  rw [e]
  exact h k

#print axioms directed
#print axioms dominates.strict
#print axioms dominates.high
#print axioms dominates.down

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
