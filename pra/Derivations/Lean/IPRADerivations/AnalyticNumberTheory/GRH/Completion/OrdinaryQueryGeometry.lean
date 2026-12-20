import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryVolumeSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountGeometry

/-! Use the field and supply observations to pay the index fee in the pointed model. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalRateAccount (item budget chart Tests ready)
open TerminalLatticeSample (OrbitSample identifies)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainCofinalSource (data)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalModelNumerals (Generated)
open RHEndpointUnit (cutoff)
open TerminalIndexCofinal (copiesAt)

variable {Γ : List (Fm PTm 1)}

def geometryCheck {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
    {Ω : Set (Fm PTm 1)} {p : OrbitSample s t} {h k : PTm 1}
    (u : Tests s t Ω p (fieldPrime s t) h k) :=
  let o := data s cutoffCoordinate t p.M (fieldPrime s t)
  let z := chart p.data p.L p.r o u.F u.τ h k u.g u.w
  TerminalRateAccount.geometry s t p.M (fieldDiscriminant s) p.r p.a.columns z (budget p)

theorem volume_of_geometry {M : PRAModel} {x : M.V} (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (guard : r.supplyGuard t ∈ theory M x) :
    let s := r.movingInputs
    let T := movingOrder t
    ∀ {p : OrbitSample s T} {h k : PTm 1} (u : Tests s T (theory M x) p (fieldPrime s T) h k),
      le (u.τ*k) (copiesAt s T p.M p.a.columns p.m) ∈ theory M x →
      geometryCheck u ∈ theory M x → volumeCheck u ∈ theory M x := by
  intro s T p h k u fit pay
  have right : r.movingInputs.rightModulus = one := by
    simp only [OrdinaryInvolutionQueryRule.Request.movingInputs,NearRowsBlockGrid.liftInputs,
      OrdinaryInvolutionQueryRule.Request.queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  have bounds := field_of_supply r t hN
  have use := ipra_uses [pay, fit, u.field, u.hF, u.hM, guard]
  have supply := item use 5
  have src := r.supply_sources t
  exact of_derivation use (TerminalRateAccount.volume_of_geometry s T p.M (fieldDiscriminant s)
    p.r p.a.columns p.m p.data p.L u.F u.τ h k u.g u.w (budget p)
    (query_modulus r) right src.wk.wk.wk.wk.wk supply.andE₂.andE₂ supply.andE₂.andE₁ (item use 4)
    (.andI bounds.andE₁.wk.wk.wk.wk.wk bounds.andE₂.andE₁.wk.wk.wk.wk.wk)
    (item use 2).andE₁ (item use 3) (item use 1) (item use 0))

#print axioms volume_of_geometry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
