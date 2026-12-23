import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryClearedValues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGramEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCompensatedVolume

/-! # The two real estimates before rounding

The same rank, rational norms and integer must work at all primes.
For the Gram norm the input is a logarithmic estimate before the
column floor. For the lifts it is a single bound for a rational
product. No witness for a rounded volume price is required. -/

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open RHEndpointUnit (cutoff)

def unroundedNorms (u : PTm 1) :=
  let q := (ordinary u).actual cutoff u
  ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
    ∃ (r v e g y d : PTm 1) (a : ZT 1),
      let w := clearingPair q r v e g y
      clearedArithmetic q r v e g y d (theory M x) ∧
        w.gramEstimate q a ∈ theory M x ∧ w.compensatedVolume q ∈ theory M x

theorem cleared_of_unrounded (u : PTm 1) (tests : unroundedNorms u) : clearedNorms u := by
  intro M x gen dom
  let q := (ordinary u).actual cutoff u
  obtain ⟨r,v,e,g,y,d,a,arith,gram,vol⟩ := tests M x gen dom
  let w := clearingPair q r v e g y
  have guard : q.supplyGuard q.tailOrder ∈ theory M x := dom.ordinary_supply u
  refine ⟨r,v,e,g,y,d,w.volumeCeiling q,arith,?_,?_⟩
  · ipra_derive [guard,gram]
    exact w.gram_of_estimate q a guard gram
  · obtain ⟨_,hy,hr,rv,_,he,_⟩ := arith
    have hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N := le_add_left _ _
    ipra_derive [guard,hr,rv,he,hy,vol]
    exact w.volume_of_compensated q hN guard he (le_trans hr rv) hy vol

theorem rh_of_unrounded_at_cutoff (tests : unroundedNorms cutoff) : RHDerivable :=
  rh_of_cleared_at_cutoff (cleared_of_unrounded cutoff tests)

#print axioms cleared_of_unrounded
#print axioms rh_of_unrounded_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
