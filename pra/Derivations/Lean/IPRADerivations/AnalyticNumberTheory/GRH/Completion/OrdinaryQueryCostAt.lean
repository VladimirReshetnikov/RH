import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetStacks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySeparateGain

/-! # One coefficient cost comparison at a requested local order

The comparison uses only the grid, the stacks and the prime.
Every successful pair of local maps passes this test at the same
threshold, including when their exponent uses the lattice surplus. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 59000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianWitness (forGrid)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalGraphColumns (testShift pair_fits_of_maps)
open RationalPrimeValuation (nonzero)
open TerminalIndexNorm (Stacks gain twist)
open TerminalIndexStack (columnTests costTests comparisons gain_of_cost)

variable {M : PRAModel} {x : M.V} (q : Request) (m : PTm 1)

def costAt (b : Stacks) (D : TerminalCorrectedGram.Data 1) (p : PTm 1) (t : ZT 1) :=
  let u := forGrid m
  let r := u.measuredRank q
  let d := TerminalThetaPolynomial.degree (pred D.degree)
  let s := testShift p (u.measuredColumns q) (u.measuredRows q) r t
  costTests D p r (u.cosetSchedule q p) d
    (inst2 b.left p (var 0)) (inst2 b.right p (var 0))
    (inst2 b.leftAux p (var 0)) (inst2 b.rightAux p (var 0)) t s

theorem cost_of_coset_maps (b : Stacks) (D : TerminalCorrectedGram.Data 1) (p : PTm 1) (t : ZT 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M x) (hp : prime p ∈ theory M x)
    (maps : cosetMapsAt q m b D p (theory M x) t) :
    costAt q m b D p t ∈ theory M x := by
  let u := forGrid m
  obtain ⟨E,F,w,fit,test⟩ := maps
  ipra_derive [guard,hp,fit,test]
  have rank := (Prf.impI (u.measured_rank q hN)).ofNil.impE guard
  have fee := u.coset_lattice_floor q hN guard hp
  unfold columnTests at test
  ipra_rcases test as ⟨field,left,right,auxL,auxR⟩
  exact .andI field (.andI auxL (.andI auxR (pair_fits_of_maps t w hp rank fee fit left right)))

theorem coefficient_twist_gain (P e K : PTm 1) (a : TerminalTraceGram.Data 1)
    (C p g v : PTm 1) (b : Stacks) (t : ZT 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M x) (hp : prime p ∈ theory M x) :
    let u := forGrid m
    let r := u.measuredRank q
    let o := unitOrbit q m P e (framedOrbit q m P e K a) C
    let D := selectedField q o
    let T := twist D g v
    let d := TerminalThetaPolynomial.degree (pred D.degree)
    nonzero (T.q r) ∈ theory M x →
    comparisons T d (inst2 b.left p (var 0)) (inst2 b.right p (var 0))
      (inst2 b.leftAux p (var 0)) (inst2 b.rightAux p (var 0)) ∈ theory M x →
    costAt q m b D p t ∈ theory M x →
    gain T p r (u.cosetSchedule q p) t ∈ theory M x := by
  intro u r o D T d nz cmp test
  ipra_derive [guard,hp,nz,cmp,test]
  have dims := (Prf.impI (u.coset_lift_ranks q hN)).ofNil.impE guard
  have rv : _ ⊢[PRAAx] le r T.columnCount := dims.andE₁.andE₂.andE₂.andE₂.andE₁
  exact gain_of_cost T p r (u.cosetSchedule q p) d _ _ _ _ t
    (testShift p (u.measuredColumns q) (u.measuredRows q) r t)
    hp (Common.one_le_succ e) rv nz (.eqRefl _) cmp test

#print axioms cost_of_coset_maps
#print axioms coefficient_twist_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
