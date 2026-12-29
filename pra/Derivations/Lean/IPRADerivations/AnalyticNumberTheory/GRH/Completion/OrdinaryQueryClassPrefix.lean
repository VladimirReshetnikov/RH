import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAllowancePlaces
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryOrderBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryPrimeChecks

/-! # Restrict the class-one sum to the far cutoff

The principal term vanishes at all later primes. Transpose it back
to prime order for the restriction, then recover the class-one sum
at the cutoff used in the smoothed prime comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 44000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.SumTactics (inst2_mul)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalDeterminantProduct (principal zero_after_far)
open TerminalGainPrice (at_variable)
open TerminalOriginalGainTranspose (classOne)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardTail (valid)

variable {Γ : List (Fm PTm 1)}

theorem class_one_prefix (z : SourceData) (w : PTm 2) (N y : PTm 1)
    (ok : Γ ⊢[PRAAx] valid z y)
    (inside : Γ ⊢[PRAAx] le (scalarAt z.far y) N) :
    Γ ⊢[PRAAx] classOne z w N y ≐ classOne z w (scalarAt z.far y) y := by
  unfold valid at ok
  ipra_rcases ok as ⟨hQ,hx,hN,hb,div,_⟩
  refine (principal_fubini z w N y).eqSymm.eqTrans
    (Prf.eqTrans ?_ (principal_fubini z w (scalarAt z.far y) y))
  ipra_sum_cut from inside [_hi] with [hQ,hx,hN,hb,div] using [subst_scalarAt]
  rw [inst2_mul]
  exact mul_eq_zero_of_left (zero_after_far z _ (Syn.shift y)
    hQ hx hN hb div (le_add_right _ _)).andE₁

theorem sample_class_prefix (q : Request) (M R : PTm 1) (w : PTm 2)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (far : Γ ⊢[PRAAx] le (sampleSource q M).far (sampleSource q M).exceptionPrime) :
    let z := principalData q q.tailOrder R
    Γ ⊢[PRAAx] classOne (sampleSource q M) w (orderLimit q M) (var 0) ≐
      classOne z w z.far (var 0) := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder one
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have high : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have ok := valid_source s t one (fieldPrime s t) (query_modulus q) src high (le_refl _)
  have cut : Γ ⊢[PRAAx] le (scalarAt z.far (var 0)) (orderLimit q M) := by
    rw [at_variable]
    exact le_trans far (le_succ_self _)
  have h := class_one_prefix z w (orderLimit q M) (var 0) ok cut
  rw [at_variable] at h
  exact h

#print axioms class_one_prefix
#print axioms sample_class_prefix

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
