import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryInfiniteSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryRateSamples

/-! Two ways to supply a sample at a nonstandard cutoff. The older hypothesis on all nonstandard generators suffices, and the computed-price criterion needs only the smaller class of inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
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

variable {Γ : List (Fm PTm 1)}

theorem nonstandard_generator (M : PRAModel) (x z : M.V) (gen : Generated M x)
    (high : M.Nonstandard z) : M.Nonstandard x := by
  rcases M.standard_or_nonstandard x with ⟨j,rfl⟩ | h
  · obtain ⟨k,rfl⟩ := numeral_surjective M j gen z
    have high' : M.tm.Holds (lt (num k : PTm 1) (num k)) ![M.numVal j] := by
      apply (TerminalHenkin.above M _ (num k) k).mpr
      rw [M.eval_num_one]
      exact high k
    have no : [lt (num k : PTm 1) (num k)] ⊢[PRAAx] Fm.bot :=
      lt_irrefl _ _ .hyp0
    exact False.elim (M.sound no ![M.numVal j] (by simpa using high'))
  · exact h

theorem infinity_of_nonstandard (y : PTm 1) (h : nonstandardSamples y) : samplesAtInfinity y :=
  fun M x gen high => h M x gen (nonstandard_generator M x _ gen high)

def ratesAtInfinity (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x →
    M.Nonstandard (M.tm.eval cutoffCoordinate ![x]) →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Sample r.movingInputs (movingOrder r.tailOrder) (theory M x))

theorem infinity_of_rates (y : PTm 1) (h : ratesAtInfinity y) : samplesAtInfinity y :=
  fun M x gen high guard => calibrate_at y M x gen guard (h M x gen high guard)

#print axioms nonstandard_generator
#print axioms infinity_of_nonstandard
#print axioms infinity_of_rates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
