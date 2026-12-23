import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedNormProducts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryIndexFunding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantTwistGains
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalMargin

/-! # Local determinant estimates at the ordinary field prime

The same index estimate applies at every prime in the support. Its
width comes from the selected source and the height calculation gives
nonvanishing of the powered determinant. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RationalPrimeValuation (nonzero)
open RationalProductValues (nonzero_of_power)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open TerminalDeterminantProduct (combinedRow cofinal_margin localStacks twistGains
  local_stacks_of_twist_gains)
open TerminalIndexNorm (gammaRatio volumeRatio twistInput)

variable {M : PRAModel} {x : M.V}

theorem local_stacks_of_supply (q : Request) (m P τ h r N : PTm 1) (a : TerminalCorrectedGram.Data 1) (g v B : PTm 2)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M x)
    (hm : le one a.degree ∈ theory M x)
    (hn : nonzero (scalarPower (a.q r) (succ P)) ∈ theory M x)
    (live : Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      nonzero (gammaRatio a g) ⋏ nonzero (volumeRatio a v)) ∈ theory M x) :
    let z := principalData q q.tailOrder (succ m)
    let Q := scalarPower (a.q r) (succ P)
    let f := twistInput z (succ P) τ h a g v B
    let A := (f.chart r).clearing
    twistGains z (succ P) τ h r a g v B N (theory M x) →
    localStacks z Q A r N (combinedRow z A r (f.chart r).combined) (theory M x) := by
  intro z Q f A tests
  have src := q.supply_sources q.tailOrder
  let t := movingOrder q.tailOrder
  let s := q.movingInputs
  have margin := cofinal_margin s cutoffCoordinate t (succ m) (fieldPrime s t)
    src.andE₁ src.andE₂ (q.supply_large q.tailOrder) (Common.one_le_succ m)
  have nz := ipra_fact [hn] => nonzero_of_power (Common.one_le_succ P) hn
  refine local_stacks_of_twist_gains z (succ P) τ h r a g v B N hm nz
    (of_derivation (ipra_uses [guard]) margin.andE₁) ?_ ?_ live tests
  · ipra_derive []
    exact pw_one_le Common.one_le_two _
  intro p hp
  have funded := of_derivation (ipra_uses [guard]) (index_funded_of_supply q m (succ P) τ h p hN)
  ipra_derive [funded,hp]
  exact funded.impE hp

#print axioms local_stacks_of_supply

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
