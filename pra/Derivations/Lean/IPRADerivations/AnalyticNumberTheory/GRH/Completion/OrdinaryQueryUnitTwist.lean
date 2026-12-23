import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTwistGains
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexExceptions

/-! # One ordinary Gram norm with prime-dependent twists

The polynomial estimates and the finite gains now refer to the same
selected table. There is no additional choice of ranks, index, chart
or numerator. The existence of suitable tables and estimates is open. -/

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_imp_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RHEndpointUnit (cutoff)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open RationalValuationColumn (chargesAt)
open SpreadRamifiedIndex (OrbitWitness)
open TerminalDeterminantProduct (chartHeightTest combinedRow localStacks
  twistGains principalChartCap chart_estimates_at_point)
open TerminalIndexCofinal (copiesAt)
open TerminalIndexNorm (gammaRatio volumeRatio)
open TerminalJoinNearBound (rankFraction)
open TerminalIndexStack (powerBasis)
open TerminalLatticeSample (fixed)
open TerminalSourceCredit (count)

/-- The dimensions can come directly from the target space. The same
rational number and correction rows enter both sets of estimates.
In particular Q may combine norms from several fields. -/
def directRowTests (q : Request) (m P τ d r Q : PTm 1) (E : TerminalCorrectedGram.Data 1)
    (G V : ZB) (Ω : Set (Fm PTm 1)) : Prop :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let z := principalData q q.tailOrder (succ m)
  let B := powerBasis E.degree
  let b := (TerminalIndexNorm.input z (succ P) τ d G V E B).chart r
  let N := count z + succ (denominatorOf Q)
  let k := E.columnCount
  le one d ∈ Ω ∧ le one r ∈ Ω ∧ le r k ∈ Ω ∧ rankFraction s cutoffCoordinate t r k ∈ Ω ∧
    le one E.degree ∈ Ω ∧ le (τ*d) (copiesAt s t (succ m) k d) ∈ Ω ∧ nonzero Q ∈ Ω ∧
    chartHeightTest s t (succ m) I Q r k b ∈ Ω ∧
    localStacks z Q b.clearing r N (combinedRow z b.clearing r b.combined) Ω

def directRows (y : PTm 1) :=
  let q := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ (m P τ d r Q : PTm 1) (E : TerminalCorrectedGram.Data 1) (G V : ZB),
      directRowTests q m P τ d r Q E G V (theory M x)

theorem valuation_of_direct_rows (y : PTm 1) (tests : directRows y) : valuationNorms y := by
  intro M x gen dom _
  obtain ⟨m,P,τ,d,r,Q,E,G,V,hd,hr,rv,fit,degree,copies,nz,ht,rows⟩ := tests M x gen dom
  let q := (ordinary y).actual cutoff y
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let z := principalData q q.tailOrder (succ m)
  let B := powerBasis E.degree
  let b := (TerminalIndexNorm.input z (succ P) τ d G V E B).chart r
  let k := E.columnCount
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply y
  have src := of_derivation (ipra_uses [guard]) (q.supply_sources q.tailOrder)
  have disc := of_derivation (ipra_uses [guard]) (field_of_supply q q.tailOrder hN)
  have hB : le one (succ m) ∈ theory M x := by
    ipra_derive []
    exact Common.one_le_succ m
  have hP : le one (succ P) ∈ theory M x := by
    ipra_derive []
    exact Common.one_le_succ P
  refine ⟨succ m,Q,b.clearing,r,k,principalChartCap s t (succ m) I Q r k b,?_⟩
  exact chart_estimates_at_point s t (succ m) I Q r k b d (τ*d) gen
    (query_modulus q) (query_right_modulus q) src guard.2.2 guard.2.1 hB ⟨disc.1,disc.2.1⟩
    hd hr rv fit degree hP copies nz ht rfl rows

theorem rh_of_direct_rows_at_cutoff (tests : directRows cutoff) : RHDerivable :=
  rh_of_valuation_norms_at_cutoff (valuation_of_direct_rows cutoff tests)

def selectedField (q : Request) (w : OrbitWitness) :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let E := (w.withBasis s t I).frame
  fixed E.trace E.cut (w.selectedRank s t I)

def twistRows (q : Request) (w : OrbitWitness) (g v : PTm 2) : LiftRows :=
  let a := selectedField q w
  ⟨powerBasis a.degree,chargesAt (gammaRatio a g) w.frame.power,
    chargesAt (volumeRatio a v) w.frame.power⟩

def unitTwistTests (q : Request) (m P e : PTm 1) (ξ : OrbitWitness) (C i u : PTm 1)
    (g v : PTm 2) (Ω : Set (Fm PTm 1)) : Prop :=
  let w := unitOrbit q m P e ξ C
  let E := selectedField q w
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let r := w.selectedRank s t I
  let z := principalData q q.tailOrder (succ m)
  let Q := scalarPower (E.q r) (succ P)
  let N := count z + succ (denominatorOf Q)
  orbitAt q (sizedFrame m P e ξ) ∈ Ω ∧
  unitColumnTests q m P e ξ C (twistRows q w g v) i u ∈ Ω ∧
    Fm.all (lt (var 0) (Syn.shift N) ⟶ prime (var 0) ⟶
      nonzero (gammaRatio E g) ⋏ nonzero (volumeRatio E v)) ∈ Ω ∧
    twistGains z (succ P) (w.scheduledSteps s t I) w.maps.width r E g v (powerBasis E.degree) N Ω

def unitTwistNorms (y : PTm 1) :=
  let q := (ordinary y).actual cutoff y
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ (m P e : PTm 1) (ξ : OrbitWitness) (C i u : PTm 1) (g v : PTm 2),
      unitTwistTests q m P e ξ C i u g v (theory M x)

theorem direct_of_unit_twists (y : PTm 1) (tests : unitTwistNorms y) : directRows y := by
  intro M x gen dom
  obtain ⟨m,P,e,ξ,C,i,u,g,v,raw,col,live,gains⟩ := tests M x gen dom
  let q := (ordinary y).actual cutoff y
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let I := fieldDiscriminant s
  let w := unitOrbit q m P e ξ C
  let J := twistRows q w g v
  let E := selectedField q w
  let r := w.selectedRank s t I
  let τ := w.scheduledSteps s t I
  let d := w.maps.width
  have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply y
  have ranks : liftRanks q w ∈ theory M x :=
    mem_imp_iff.mp (of_derivation (ipra_uses [guard]) (ranks_at_orbit q w hN)) raw
  have degree : le one (succ e) ∈ theory M x := by
    ipra_derive []
    exact Common.one_le_succ _
  have arch := height_of_unit_column q m P e ξ C J i u hN guard raw col
  let z := principalData q q.tailOrder (succ m)
  let Q := scalarPower (E.q r) (succ P)
  let N := count z + succ (denominatorOf Q)
  have rows := local_stacks_of_supply q m P τ d r N E g v (powerBasis E.degree)
    hN guard degree arch.1 live gains
  exact ⟨m,P,τ,d,r,Q,E,J.gamma,J.volume,ranks.2.1,ranks.2.2.1,ranks.2.2.2.1,ranks.2.2.2.2.1,
    degree,ranks.2.2.2.2.2.2.1,arch.1,arch.2,rows⟩

theorem rh_of_unit_twists_at_cutoff (tests : unitTwistNorms cutoff) : RHDerivable :=
  rh_of_direct_rows_at_cutoff (direct_of_unit_twists cutoff tests)

#print axioms valuation_of_direct_rows
#print axioms rh_of_direct_rows_at_cutoff
#print axioms direct_of_unit_twists
#print axioms rh_of_unit_twists_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
