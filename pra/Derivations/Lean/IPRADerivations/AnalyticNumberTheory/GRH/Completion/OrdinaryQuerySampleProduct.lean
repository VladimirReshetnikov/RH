import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedMinimum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampleOrders

/-! # A single nonzero rational satisfying the sampled prime inequalities

Use the least admissible signed valuation at every prime below N.
Beyond N both factors have valuation zero, which suffices once N
covers the far cutoff. N may be increased to take advantage of
further negative orders. -/

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderAdmissibleRanks (nearRank)
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalLogarithmRate (lowerMeshNum lowerMeshDen)
open RationalPrimeValuation (nonzero value one_value prescribed prescribed_nonzero prescribed_fits
  prescribed_minimal prescribed_outside)
open TerminalDeterminantProduct (withLog)
open TerminalOriginalPrimeLoss (small_zero_at_cutoff)

variable {Γ : List (Fm PTm 1)} (q : Request) (r v e M N : PTm 1) {p : PTm 1}

def sampleProduct := prescribed (sampleOrders q r v e M) (var 0) N

theorem sample_product_nonzero : Γ ⊢[PRAAx] nonzero (sampleProduct q r v e M N) :=
  prescribed_nonzero _ _ _

private theorem mult_positive :
    let F := (clearingPair q r v e scalarOne scalarOne).factors
    Γ ⊢[PRAAx] le one (nearRank cutoffCoordinate*F.power) :=
  Common.one_le_mul _ _ (pw_one_le Common.one_le_two _) (Common.one_le_succ _)

theorem sample_product_below (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N) :
    let z := principalData q q.tailOrder one
    let w := clearingPair q r v e (sampleProduct q r v e M N) scalarOne
    Γ ⊢[PRAAx] w.sampledValue q M (pw p (enlargedCharge q e p)) (e*z.lifts*z.rank) p := by
  have fit := prescribed_fits (sampleOrders q r v e M) (var 0) N hp hi
    (pw_one_le Common.one_le_two p) (mult_positive q r v e) (orders_at q r v e M p)
  dsimp only [NormPair.sampledValue,NormPair.localAt]
  rw [clearing_error_eq q r v e (sampleProduct q r v e M N) scalarOne]
  dsimp only [NormPair.factors,clearingPair,sampleProduct] at fit ⊢
  exact fit

theorem sample_product_minimal (g y : PTm 1) (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N)
    (paid : let z := principalData q q.tailOrder one
            Γ ⊢[PRAAx] (clearingPair q r v e g y).sampledValue q M
              (pw p (enlargedCharge q e p)) (e*z.lifts*z.rank) p) :
    Γ ⊢[PRAAx] zle (value p (sampleProduct q r v e M N)) (value p g + value p y) := by
  dsimp only [NormPair.sampledValue,NormPair.localAt] at paid
  rw [clearing_error_eq q r v e g y] at paid
  refine prescribed_minimal (sampleOrders q r v e M) (var 0) N hp hi (pw_one_le Common.one_le_two p)
    (mult_positive q r v e) (orders_at q r v e M p) ?_
  dsimp only [NormPair.factors,clearingPair] at paid ⊢
  exact paid

theorem sample_product_above (hp : Γ ⊢[PRAAx] prime p)
    (far : Γ ⊢[PRAAx] le (principalData q q.tailOrder one).far N) (late : Γ ⊢[PRAAx] le N p) :
    let z := principalData q q.tailOrder one
    let w := clearingPair q r v e (sampleProduct q r v e M N) scalarOne
    Γ ⊢[PRAAx] w.sampledValue q M (pw p (enlargedCharge q e p)) (e*z.lifts*z.rank) p := by
  intro z w
  let y := withLog z (lowerMeshNum z.base M) (lowerMeshDen z.base M)
  have off := small_zero_at_cutoff z.twist p z.far (le_trans far late)
  have zeroQ := prescribed_outside (sampleOrders q r v e M) (var 0) N hp late
  exact w.localAt_nonpositive q _ _ _ (NormPair.off_threshold y off)
    (IntOrder.zle_congr rfl (ZT.toZ_eq zeroQ).symm (IntOrder.zle_refl _))
    (IntOrder.zle_congr rfl (ZT.toZ_eq (one_value p hp).andE₂).symm (IntOrder.zle_refl _))

#print axioms sample_product_nonzero
#print axioms sample_product_below
#print axioms sample_product_minimal
#print axioms sample_product_above

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
