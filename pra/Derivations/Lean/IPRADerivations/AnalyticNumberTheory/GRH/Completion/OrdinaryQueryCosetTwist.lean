import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSignedGain

/-! # Allowing the signed order to pay for a weaker local lift

Use the same greedy coset columns for all primes. At a given
prime the coefficient maps may use a smaller exponent whenever
the signed lattice order covers the difference. The scheduled
exponent itself is always admissible. -/

set_option autoImplicit false
set_option maxHeartbeats 6100000
set_option maxRecDepth 60000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GaussianWitness (forGrid)
open OrdinaryInvolutionQueryRule (Request)
open Primes (prime)
open RationalLocalLattice (rowLatticeVal)
open RationalPrimeValuation (nonzero)
open TerminalIndexNorm (gain gain_of_signed signed_gain twist)
open TerminalIndexSplit (scalar)
open TerminalIndexStack (comparisons columnTests)

variable {Γ : List (Fm PTm 1)} {M : PRAModel} {x : M.V} (q : Request) (m P e K : PTm 1)
  (a : TerminalTraceGram.Data 1) (C : PTm 1)

def GaussianWitness.shiftFits (v : GaussianWitness) (q : Request) (p : PTm 1) (t w : ZT 1) :=
  let r := v.measuredRank q
  let μ := rowLatticeVal p (v.measuredColumns q) (v.measuredRows q) r
  zle (ZT.ofNat r*t - ZT.ofNat (v.cosetSchedule q p)) (ZT.ofNat r*w + μ)

theorem GaussianWitness.scheduled_shift (v : GaussianWitness) (q : Request) (p : PTm 1) (t : ZT 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] v.shiftFits q p t t := by
  have fee := v.coset_lattice_floor q hN guard hp
  unfold shiftFits
  ipra_zle zsl fee

theorem framed_orbit (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] orbitAt q (sizedFrame m P e (framedOrbit q m P e K a)) := by
  have h := (forGrid m).coset_orbit_data q hN
  exact .andI (.andI h.andE₁.andE₁ (.andI (Common.one_le_succ P) h.andE₁.andE₂.andE₂)) h.andE₂

theorem coset_twist_gain (p g v A B X Y : PTm 1) (t : ZT 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : q.supplyGuard q.tailOrder ∈ theory M x) (hp : prime p ∈ theory M x) :
    let u := forGrid m
    let r := u.measuredRank q
    let o := unitOrbit q m P e (framedOrbit q m P e K a) C
    let b := twist (selectedField q o) g v
    let d := TerminalThetaPolynomial.degree (pred b.degree)
    nonzero (b.q r) ∈ theory M x →
    comparisons b d A B X Y ∈ theory M x →
    (∃ (E F : PTm 1) (w : ZT 1), u.shiftFits q p t w ∈ theory M x ∧
      columnTests b p (scalar p (-w)) (u.measuredColumns q) (u.measuredRows q)
        r d A B X Y E F ∈ theory M x) →
    gain b p r (u.cosetSchedule q p) t ∈ theory M x := by
  intro u r o b d nz cmp cols
  obtain ⟨E,F,w,fit,test⟩ := cols
  ipra_derive [guard,hp,nz,cmp,fit,test]
  have rank := (Prf.impI (u.measured_rank q hN)).ofNil.impE guard
  have dims := (Prf.impI (u.coset_lift_ranks q hN)).ofNil.impE guard
  have rv : _ ⊢[PRAAx] le r b.columnCount := dims.andE₁.andE₂.andE₂.andE₂.andE₁
  have floor := signed_gain b p r (u.measuredColumns q) (u.measuredRows q) d A B X Y E F w
    hp (Common.one_le_succ e) rv nz (.eqRefl _) rank cmp test
  exact gain_of_signed b p r (u.cosetSchedule q p) (u.measuredColumns q) (u.measuredRows q) t w floor fit

#print axioms GaussianWitness.scheduled_shift
#print axioms framed_orbit
#print axioms coset_twist_gain

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
