import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryChainSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountVolume

/-! Discharge the rank, timing, source and discriminant guards for the combined volume estimate and index bound in the theory of the actual query. -/

set_option autoImplicit false
set_option maxHeartbeats 1790000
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

def volumeCheck {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1}
    {Ω : Set (Fm PTm 1)} {p : OrbitSample s t} {h k : PTm 1}
    (u : Tests s t Ω p (fieldPrime s t) h k) :=
  let o := data s cutoffCoordinate t p.M (fieldPrime s t)
  let z := chart p.data p.L p.r o u.F u.τ h k u.g u.w
  TerminalRateAccount.volumeBalance s t p.M (fieldDiscriminant s) p.r p.a.columns p.m z (budget p)

theorem chain_of_volume {M : PRAModel} {x : M.V} (r : Request) (t : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) r.N)
    (guard : r.supplyGuard t ∈ theory M x) :
    let s := r.movingInputs
    let T := movingOrder t
    ∀ {p : OrbitSample s T} {h k : PTm 1} (u : Tests s T (theory M x) p (fieldPrime s T) h k),
      volumeCheck u ∈ theory M x → chainCheck u ∈ theory M x := by
  intro s T p h k u pay
  have right : r.movingInputs.rightModulus = one := by
    simp only [OrdinaryInvolutionQueryRule.Request.movingInputs,NearRowsBlockGrid.liftInputs,
      OrdinaryInvolutionQueryRule.Request.queryPairedSource,NearRowsBlockGrid.lift,
      SignedGammaWindowSelection.Grid.scalarAt,one,PTm.subst_succ,PTm.subst_zero]
  have bounds := field_of_supply r t hN
  have use := prepend pay (prepend u.orbit (prepend u.hM (prepend guard (by simp [Uses] : Uses (theory M x) []))))
  have supply := item use 3
  have src := r.supply_sources t
  have rank := u.rank_bounds src.wk.wk.wk supply.andE₂.andE₂ (item use 2) (item use 1)
  exact close (maximal M x) use (TerminalRateAccount.chain_of_volume p.M (fieldDiscriminant s)
    p.r p.a.columns p.m _ (budget p) (query_modulus r) right src.wk.wk.wk supply.andE₂.andE₂
    supply.andE₂.andE₁ (item use 2) (.andI bounds.andE₁.wk.wk.wk bounds.andE₂.andE₁.wk.wk.wk)
    rank (item use 0))

#print axioms chain_of_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
