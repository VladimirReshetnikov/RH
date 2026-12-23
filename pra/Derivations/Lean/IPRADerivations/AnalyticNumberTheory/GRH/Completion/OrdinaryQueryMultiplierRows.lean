import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexMultiplierLattice

/-! # A determinant criterion with two fixed rational multipliers

The source width, number of steps, selected rank and target dimension
are independent of any particular representation of the orbit. Use a
single rational value for the maximal column price and all local
tests. It may combine determinants from different fields. Constructing the data
and proving these estimates are separate obligations.
-/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 40000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open Primes (prime)
open RHEndpointUnit (cutoff)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open TerminalDeterminantProduct (atThresholds chartFees chartHeightTest chartLogBound chart_of_column_log
  cofinal_margin columnArch columnLimit column_limit principalPrice valuationClearing valuationRow)
open TerminalIndexCofinal (copiesAt)
open TerminalIndexNorm (multiplierInput multiplierGain stacks_of_multiplier_gains)
open TerminalIndexStack (powerBasis)
open TerminalJoinNearBound (rankFraction)
open TerminalRateClearing (denominator)
open TerminalSourceCredit (count)

def multiplierTests (q : Request) (m P τ d r U : PTm 1) (a : TerminalCorrectedGram.Data 1) (G V : ZB)
    (g v : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let f := multiplierInput z (succ P) τ d a G V g v (powerBasis a.degree)
  let b := f.chart r
  let h := b.clearing
  let Q := scalarPower U (succ P)
  let extra := succ (denominatorOf Q)
  let N := count z + extra
  let k := a.columnCount
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
  let C := columnLimit s t B I c.mesh c.horizon
  let A := columnArch s t B r C (ZT.ofNat zero) (ZT.ofNat zero)
  le one d ∈ Ω ∧ le one r ∈ Ω ∧ le r k ∈ Ω ∧ rankFraction s cutoffCoordinate t r k ∈ Ω ∧
    le one a.degree ∈ Ω ∧ le (τ*d) (copiesAt s t B k d) ∈ Ω ∧
    nonzero U ∈ Ω ∧ nonzero g ∈ Ω ∧ nonzero v ∈ Ω ∧
    chartLogBound U (succ P) a.degree (a.auxiliary r) (denominator s cutoffCoordinate t B) A ∈ Ω ∧
    chartFees s t B I k N c.mesh c.horizon b (ZT.ofNat zero) (ZT.ofNat zero) ∈ Ω ∧
    ∀ p : PTm 1, lt p N ∈ Ω → prime p ∈ Ω →
      atThresholds z Q h r p b.combined Ω
        (fun w => multiplierGain z (succ P) τ d r a G V g v U p w ∈ Ω)

def multiplierNorms (y : PTm 1) :=
  let q := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ (m P τ d r U : PTm 1) (a : TerminalCorrectedGram.Data 1) (G V : ZB) (g v : PTm 1),
      multiplierTests q m P τ d r U a G V g v (theory M x)

theorem direct_of_multipliers (y : PTm 1) (tests : multiplierNorms y) : directRows y := by
  intro M x gen dom
  obtain ⟨m,P,τ,d,r,U,a,G,V,g,v,hd,hr,rv,fit,he,copies,_,_,_,log,fees,gains⟩ :=
    tests M x gen dom
  let q := (ordinary y).actual cutoff y
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let B := succ m
  let z := principalData q q.tailOrder B
  let f := multiplierInput z (succ P) τ d a G V g v (powerBasis a.degree)
  let b := f.chart r
  let h := b.clearing
  let Q := scalarPower U (succ P)
  let extra := succ (denominatorOf Q)
  let N := count z + extra
  let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
  let C := columnLimit s t B I c.mesh c.horizon
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply y
  have src := q.supply_sources q.tailOrder
  have margin := cofinal_margin s cutoffCoordinate t B (fieldPrime s t)
    src.andE₁ src.andE₂ (q.supply_large q.tailOrder) (Common.one_le_succ m)
  have height : (nonzero Q ⋏ chartHeightTest s t B I Q r a.columnCount b) ∈ theory M x := by
    have sources := of_derivation (ipra_uses [guard]) src
    have disc := of_derivation (ipra_uses [guard]) (field_of_supply q q.tailOrder hN)
    ipra_derive [sources,disc,guard,hr,rv,he,log,fees]
    have large := guard.andE₂.andE₂
    have places := le_trans (le_add_right (cutoffWithPlaces s t) _) (le_trans (le_add_right _ _) large)
    have lim := (column_limit s t B I c.mesh c.horizon (query_modulus q) sources.andE₁ places).1
    exact chart_of_column_log s t B I r U f C (ZT.ofNat zero) (ZT.ofNat zero)
      (query_modulus q) (query_right_modulus q) sources large guard.andE₂.andE₁
      (Common.one_le_succ m) hr (.andI disc.andE₁ disc.andE₂.andE₁) (le_trans hr rv)
      he (Common.one_le_succ P) log lim fees
  refine ⟨m,P,τ,d,r,Q,a,f.gamma,f.volume,hd,hr,rv,fit,he,copies,height.1,height.2,?_⟩
  refine stacks_of_multiplier_gains z (succ P) τ d r a G V g v U (powerBasis a.degree) N
    (of_derivation (ipra_uses [guard]) margin.andE₁) ?_ he gains
  ipra_derive []
  exact pw_one_le Common.one_le_two _

theorem rh_of_multipliers_at_cutoff (tests : multiplierNorms cutoff) : RHDerivable :=
  rh_of_direct_rows_at_cutoff (direct_of_multipliers cutoff tests)

#print axioms direct_of_multipliers
#print axioms rh_of_multipliers_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
