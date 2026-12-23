import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitTwist
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistGain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistLattice

/-! # The selected matrix at an arbitrary prime

The graph divisor is priced by the same orbit selection that supplies
the rank fraction. Adding the paired trace data preserves the selected
matrix, so the local tests can use either its changed columns or a
lattice for the resulting multiplication action. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation mem_imp_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RationalGraphColumns (divisor)
open RationalLocalLattice (scaledLattice)
open RationalPrimeValuation (nonzero)
open TerminalIndexEffective (request)
open TerminalIndexNorm (gain gain_of_mixed gain_of_lattice mixedAction twist)
open TerminalIndexSplit (scalar)
open TerminalIndexStack (comparisons graphTests)
open SpreadRamifiedIndex (OrbitWitness)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)

theorem selected_graph_of_supply (q : Request) (w : OrbitWitness) (p : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    let z := principalData q q.tailOrder w.M
    let r := w.selectedRank s t I
    let τ := w.scheduledSteps s t I
    let W := w.selectedW s t I
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] orbitAt q w ⟶ prime p ⟶
      le (val p (divisor W w.maps.rows r)) (request z one τ w.maps.width p (var 0)) := by
  intro s t I z r τ W
  have disc := field_of_supply q q.tailOrder hN
  have src := q.supply_sources q.tailOrder
  have guard : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  ipra_enter [orbit,hp] with [disc,src,guard]
  have price := (w.selection_with_graph s t I (query_modulus q) src
    guard.andE₂.andE₂ guard.andE₂.andE₁ (.andI disc.andE₁ disc.andE₂.andE₁) orbit).andE₂
  exact SpreadRamifiedIndex.request_at z τ w.maps.width
    (d := divisor W w.maps.rows r) (x := var 0) hp price

variable {M : PRAModel} {x : M.V}

/-- Use the unpowered twisted Gram norm at the given prime. The
selected width, rank and graph price require no local assumptions. -/
theorem unit_gain_of_selected_tests (q : Request) (m P e : PTm 1) (ξ : OrbitWitness)
    (C g v p A B X Y : PTm 1) (u : ZT 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M x)
    (raw : orbitAt q (sizedFrame m P e ξ) ∈ theory M x) (hp : prime p ∈ theory M x) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    let w := unitOrbit q m P e ξ C
    let z := principalData q q.tailOrder (succ m)
    let r := w.selectedRank s t I
    let c := request z one (w.scheduledSteps s t I) w.maps.width p (var 0)
    let W := w.selectedW s t I
    let R := w.maps.rows
    let b := twist (selectedField q w) g v
    let d := TerminalThetaPolynomial.degree (pred b.degree)
    nonzero (b.q r) ∈ theory M x →
    comparisons b d A B X Y ∈ theory M x →
    (graphTests b p (scalar p (-u)) W R r d A B X Y ∈ theory M x ∨
      scaledLattice p (mixedAction b r W R d A B X Y) b.degree (ZT.ofNat (two*r)*u) ∈ theory M x) →
    gain b p r c u ∈ theory M x := by
  intro s t I w z r c W R b d nz cmp tests
  have price : le (val p (divisor W R r)) c ∈ theory M x :=
    mem_imp_iff.mp (mem_imp_iff.mp
      (of_derivation (ipra_uses [guard]) (selected_graph_of_supply q w p hN)) raw) hp
  have fit : le r b.columnCount ∈ theory M x :=
    (mem_imp_iff.mp (of_derivation (ipra_uses [guard]) (ranks_at_orbit q w hN)) raw).2.2.2.1
  rcases tests with cols | stable
  · ipra_derive [hp,fit,nz,price,cmp,cols]
    exact gain_of_mixed b p r c W R d A B X Y u hp (Common.one_le_succ e) fit nz
      (.eqRefl _) price cmp cols
  · ipra_derive [hp,fit,nz,price,cmp,stable]
    exact gain_of_lattice b p r c W R d A B X Y u hp (Common.one_le_succ e) fit nz
      (.eqRefl _) price cmp stable

#print axioms selected_graph_of_supply
#print axioms unit_gain_of_selected_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
