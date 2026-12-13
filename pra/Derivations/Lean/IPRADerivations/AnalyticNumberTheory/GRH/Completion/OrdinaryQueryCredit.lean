import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountChain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySamples

/-! Apply the three credit reductions to the account of an individual sample. Its schedule uses the computed discriminant and has both the required mesh and horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 1880000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item chainBalance budget chart Tests ready)
open TerminalLatticeSample (OrbitSample identifies)
open NearRowsCofinal (cutoffCoordinate)
open TerminalGainCofinalSource (data)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open TerminalModelNumerals (Generated)
open RHEndpointUnit (cutoff)

variable {Γ : List (Fm PTm 1)}

def chainCheck {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
    {Ω : Set (Fm PTm 1)} {p : OrbitSample s t} {h k : PTm 1}
    (u : Tests s t Ω p (fieldPrime s t) h k) :=
  let o := data s cutoffCoordinate t p.M (fieldPrime s t)
  let z := chart p.data p.L p.r o u.F u.τ h k u.g u.w
  chainBalance s t p.M (fieldDiscriminant s) p.r p.a.columns p.m z (budget p)

theorem affordable_of_chain {M : PRAModel} {x : M.V} (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (guard : r.supplyGuard t ∈ theory M x) :
    let s := r.movingInputs
    let T := movingOrder t
    ∀ {p : OrbitSample s T} {h k : PTm 1} (u : Tests s T (theory M x) p (fieldPrime s T) h k),
      chainCheck u ∈ theory M x → u.affordable (fieldDiscriminant s) ∈ theory M x := by
  intro s T p h k u pay
  have src := r.supply_sources t
  have bounds := field_of_supply r t hN
  have use := prepend pay (prepend u.hM (prepend guard (by simp [Uses] : Uses (theory M x) [])))
  have supply := item use 2
  exact close (maximal M x) use (TerminalRateAccount.of_chain s T p.M (fieldDiscriminant s)
    p.r p.a.columns p.m _ (budget p) (query_modulus r) src.wk.wk supply.andE₂.andE₂
    supply.andE₂.andE₁ (item use 1) (.andI bounds.andE₁.wk.wk bounds.andE₂.andE₁.wk.wk)
    (item use 0))

#print axioms affordable_of_chain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
