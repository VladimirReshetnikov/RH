import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrimeRecurrenceResidual
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimeChecks

/-! The ordinary field window supplies the level comparison. The generated model may choose either certificate at each residual prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item row)
open TerminalLatticeSample (OrbitSample localCheck fieldInput)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainCofinalSource (data cofinal_ready ready)
open TerminalStandardTail (valid)
open TerminalGainPrice (at_variable)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalModelNumerals (Generated)
open RHEndpointUnit (cutoff)
open SpreadGreedyScalar (translates)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderCenterName (source)
open TerminalPrimeRecurrence (choices local_of_residual)
open GammaEulerMesh (factorial_positive)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem dominates.residual_probes (dom : dominates M x) (gen : Generated M x) (y F : PTm 1) :
    let r := (ordinary y).actual RHEndpointUnit.cutoff y
    let s := r.movingInputs
    let t := movingOrder r.tailOrder
    ∀ p : OrbitSample s t, le one p.M ∈ theory M x → fieldInput p.data p.L p.r ∈ theory M x →
      let o := data s cutoffCoordinate t p.M (fieldPrime s t)
      let τ := translates s cutoffCoordinate t p.M p.a.columns p.m
      choices o F τ (two*p.m) p.m p.r p.data p.L (theory M x) →
      localCheck p.data p.L p.r o F τ (two*p.m) p.m (row o F one) (row o F p.a.columns) p.u
        ∈ theory M x := by
  intro r s t p hM field o τ hs
  exact local_of_residual o F τ (two*p.m) p.m p.r p.data p.L p.u gen
    (dom.valid_source y p.M (fieldPrime s t) hM) (dom.fieldWindow y p.M).1 field.1 hs

#print axioms dominates.residual_probes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
