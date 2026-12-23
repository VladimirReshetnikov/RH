import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClearingPair
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryLocalValue

/-! # A sufficient test on two rational norms and one integer

One common denominator controls the projection prices. At each prime
it is charged only through its valuation. The tests require the
actual rank fraction, two nonzero norms, their real estimates and
the local comparison for the same pair at every prime in range.
The construction of such data in each model is still required. -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory of_derivation mem_and_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Primes (prime)
open RHEndpointUnit (cutoff)
open RationalPrimeValuation (nonzero)
open SignedPrimeHeight (valuationRow)
open TerminalJoinNearBound (rankFraction)

def localInputs (q : Request) (r v e g y d : PTm 1) (Ω : Set (Fm PTm 1)) :=
  let w := clearingPair q r v e g y
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  le one r ∈ Ω ∧ le r v ∈ Ω ∧
    rankFraction q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) r v ∈ Ω ∧
    le one e ∈ Ω ∧
    w.projectorSize q d ∈ Ω ∧
    ∀ p : PTm 1, lt p (F.scale q).N ∈ Ω → prime p ∈ Ω →
      w.localValue q d (F.degree*z.rank) p ∈ Ω

def clearedArithmetic (q : Request) (r v e g y d : PTm 1) (Ω : Set (Fm PTm 1)) :=
  nonzero g ∈ Ω ∧ nonzero y ∈ Ω ∧ localInputs q r v e g y d Ω

def clearedValues (q : Request) (r v e g y d : PTm 1) (a : ZT 1) (Ω : Set (Fm PTm 1)) :=
  let w := clearingPair q r v e g y
  clearedArithmetic q r v e g y d Ω ∧ w.factors.gramBound q ∈ Ω ∧ w.volumeTest q a ∈ Ω

def clearedNorms (u : PTm 1) :=
  let q := (ordinary u).actual cutoff u
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ (r v e g y d : PTm 1) (a : ZT 1), clearedValues q r v e g y d a (theory M x)

theorem pairs_of_cleared (u : PTm 1) (tests : clearedNorms u) : pairNorms u := by
  intro M x gen dom
  let q := (ordinary u).actual cutoff u
  obtain ⟨r,v,e,g,y,d,a,⟨hg,hy,hr,rv,rank,he,fit,rows⟩,cap,price⟩ := tests M x gen dom
  let w := clearingPair q r v e g y
  let F := w.factors
  let z := principalData q q.tailOrder (F.precision q)
  let l := F.degree*z.rank
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply u
  have far : le z.far z.exceptionPrime ∈ theory M x := And.left (dom.fieldWindow u (F.precision q))
  have divide := of_derivation (ipra_uses [guard])
    (clearing_pair_scales q r v e g y Prf.hyp0).andE₂
  have proj : w.projectionTest q (valuationRow d) ∈ theory M x := by
    ipra_derive [guard,fit]
    exact w.projection_of_size q d guard fit
  have finite : w.primeTest q ∈ theory M x := by
    refine w.prime_of_local q (valuationRow d) l gen far divide proj ?_
    intro p hi hp
    have localCost := rows p hi hp
    ipra_derive [hp,hg,hy,localCost]
    exact w.local_of_value q d l p hp hg hy localCost
  refine ⟨w,?_⟩
  simp only [NormPair.tests,mem_and_iff]
  refine ⟨hr,rv,rank,he,hg,hy,cap,?_⟩
  ipra_derive [guard,he,hr,rv,hy,price,finite]
  exact w.lift_of_split q a guard he (le_trans hr rv) hy price finite

theorem rh_of_cleared_at_cutoff (tests : clearedNorms cutoff) : RHDerivable :=
  rh_of_pairs_at_cutoff (pairs_of_cleared cutoff tests)

#print axioms pairs_of_cleared
#print axioms rh_of_cleared_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
