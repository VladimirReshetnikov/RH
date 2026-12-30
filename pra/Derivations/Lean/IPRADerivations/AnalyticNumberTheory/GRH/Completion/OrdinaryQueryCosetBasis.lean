import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryBasisStacks

/-! # Prime-dependent rational completions of the actual coset selection

The selected rank and the measured rank agree by construction.
The trace data still have to supply enough observation rows. -/

set_option autoImplicit false
set_option maxHeartbeats 6300000
set_option maxRecDepth 65000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianWitness (forGrid)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open TerminalIndexNorm.Stacks (basisStacks basis_factors_at)

variable {M : PRAModel} {z : M.V}

theorem coset_basis_factors (q : Request) (m P e K : PTm 1) (a : TerminalTraceGram.Data 1)
    (C p : PTm 1) (x y : PTm 2)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M z) (hp : prime p ∈ theory M z) :
    let u := forGrid m
    let o := unitOrbit q m P e (framedOrbit q m P e K a) C
    let D := selectedField q o
    let b := basisStacks D (u.measuredColumns q) (u.measuredRows q) (u.measuredRank q) x y
    le D.columnCount D.rowCount ∈ theory M z → b.factorTestsAt D p ∈ theory M z := by
  intro u o D b rows
  ipra_derive [guard,hp,rows]
  have rank := (Prf.impI (u.measured_rank q hN)).ofNil.impE guard
  have dims := (Prf.impI (u.coset_lift_ranks q hN)).ofNil.impE guard
  exact basis_factors_at D (u.measuredColumns q) (u.measuredRows q) (u.measuredRank q)
    p x y rfl (Common.one_le_succ e) hp dims.andE₁.andE₂.andE₂.andE₂.andE₁ rows rank

#print axioms coset_basis_factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
