import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitPrincipal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAllowancePlaces
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeLinearTotal

/-! # The signed residual of the rational unit

The valuation of one vanishes at every prime. What remains is the
class-one term times its clearing factor, less the original weighted
loss. The identity holds on the whole chosen prime range. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open Primes (prime)
open Products (fact)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalPrimeValuation (one_value)
open SignedGammaWindowSelection.Grid (scalarAt)
open SignedPrimeHeight (linear_prime_total)
open TerminalDeterminantProduct (principal valuationRow valuation_row_at valuationAt valuationFee)
open TerminalGainFold (weighted)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (classOne)
open TerminalOriginalPrimeExponent (SourceData)

variable (z : SourceData)

theorem unit_residual_at {n : ℕ} {Γ : List (Fm PTm n)} (p y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) :
    let H := z.baseLogDen*z.baseLogDen
    Γ ⊢[PRAAx] ZT.eq ((valuationRow z scalarOne one one).val p y)
      (ZT.ofNat (scalarAt (z.lifts*H) y)*ZT.ofNat (inst2 (principal z) p y) -
        ZT.ofNat (inst2 z.signed.neg p y)) := by
  intro H
  have read := valuation_row_at z scalarOne one one p y hp
  refine ZT.eq_trans read ?_
  simp only [valuationAt,valuationFee,H,scalarAt,PTm.subst_mul,subst_scalarOne,
    one,PTm.subst_succ,PTm.subst_zero]
  apply ZT.derive
  simp only [ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_eq (one_value p hp).andE₂]
  ipra_simps
  ring

def unitLoss (w : PTm 2) (N : PTm 1) :=
  ap2 (sumF (z.signed.neg*w)) N (var 0)

theorem unit_residual {Γ : List (Fm PTm 1)} (M L N : PTm 1) :
    let w := column M L
    let H := z.baseLogDen*z.baseLogDen
    Γ ⊢[PRAAx] ZT.eq ((weighted (valuationRow z scalarOne one one) w).sum N (var 0))
      (ZT.ofNat (z.lifts*H*classOne z w N (var 0)) - ZT.ofNat (unitLoss z w N)) := by
  intro w H
  have h := linear_prime_total (Γ := Γ) (valuationRow z scalarOne one one) M L N
    (z.lifts*H) (principal z) z.signed.neg (fun hp => unit_residual_at z _ _ hp)
  apply ZT.derive
  rw [ZT.toZ_eq h,ZT.toZ_sub,ZT.toZ_ofNat,Q.mk_mul,Q.sound (principal_fubini z w N (var 0))]
  simp only [unitLoss,w,ZT.toZ_sub,ZT.toZ_ofNat,Q.mk_mul]

#print axioms unit_residual_at
#print axioms unit_residual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
