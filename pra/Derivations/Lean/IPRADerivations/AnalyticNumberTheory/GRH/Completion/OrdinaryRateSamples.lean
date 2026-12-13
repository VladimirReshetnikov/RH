import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCalibration
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryGeneratedSamples

/-! An existence criterion for the two ordinary RH cutoffs. The sample, observation clocks and prices need not be chosen by one primitive recursive program. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule.Request (movingInputs movingOrder queryPairedSource)
open RHEndpointUnit (cutoff)
open TerminalContext (Uses close)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated generatedSamples)
open TerminalRateAccount (Sample calibrate)

variable {Γ : List (Fm PTm 1)}

def rateSamples (y : PTm 1) : Prop :=
  let r := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x →
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Sample r.movingInputs (movingOrder r.tailOrder) (theory M x))

theorem calibrate_at (y : PTm 1) (M : PRAModel) (x : M.V) (gen : Generated M x) :
    let r := (ordinary y).actual cutoff y
    M.tm.Holds (r.cofinalGuard r.tailOrder) ![x] →
    Nonempty (Sample r.movingInputs (movingOrder r.tailOrder) (theory M x)) →
    Nonempty (TerminalLatticeSample.Calibrated r.movingInputs (movingOrder r.tailOrder) (theory M x)) := by
  intro r guard h
  let t := r.tailOrder
  have left : r.movingInputs.leftModulus = num 18480 := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      RHContourQuery.lift,OrdinaryInvolutionLogEulerRows.modulus,SignedGammaWindowSelection.Grid.scalarAt,
      PTm.subst_num]
  have right : r.movingInputs.rightModulus = one := by
    simp only [movingInputs,NearRowsBlockGrid.liftInputs,queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  have use : Uses (theory M x) [r.cofinalGuard t] :=
    TerminalRateAccount.prepend guard (by simp [Uses])
  obtain ⟨a⟩ := h
  have src := r.cofinal_source t
  exact calibrate gen a left right (close (maximal M x) use src.andE₁)
    (close (maximal M x) use src.andE₂) (close (maximal M x) use (r.cofinal_large t))

theorem generated_of_rate_samples (y : PTm 1) (h : rateSamples y) : generatedSamples y :=
  fun M x gen guard => calibrate_at y M x gen guard (h M x gen guard)

theorem rh_of_rate_samples (first : rateSamples cutoff) (second : rateSamples (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_generated_samples (generated_of_rate_samples _ first) (generated_of_rate_samples _ second)

#print axioms calibrate_at
#print axioms generated_of_rate_samples
#print axioms rh_of_rate_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
