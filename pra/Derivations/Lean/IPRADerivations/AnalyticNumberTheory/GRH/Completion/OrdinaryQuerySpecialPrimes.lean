import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryUnitLoss
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalMargin

/-! # Removing both special residue classes from the unit test

In the special classes the loss covers the principal contribution with
the same logarithmic weight. Compare the two sums before discarding
either term, so the remaining test keeps every ordinary loss. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 56000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP_01 prime_of_isP)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open Primes (prime)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalDeterminantProduct (principal pay_special cofinal_margin slots_le_places)
open TerminalGainCofinalPlaces (fibre_read)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (classOne)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardTail (valid subst_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- This mask is one exactly away from the two special residues. -/
def ordinaryPrimeBit (m p : PTm n) :=
  monus one (eqb (rem (pred p) m) zero + eqb (rem (succ p) m) zero)

private theorem residue_cases (m p : PTm n) :
    Γ ⊢[PRAAx] (ordinaryPrimeBit m p ≐ one) ⋎ ((ordinaryPrimeBit m p ≐ zero) ⋏
      ((rem (pred p) m ≐ zero) ⋎ (rem (succ p) m ≐ zero))) := by
  unfold ordinaryPrimeBit
  ipra_cases (eq_or_ne (rem (pred p) m) zero) as [yes,no]
  · refine .orI₂ (.andI ?_ (.orI₁ yes))
    ipra_rw [eqb_of_eq yes]
    exact le_add_right _ _
  ipra_cases (eq_or_ne (rem (succ p) m) zero) as [hit,miss] with [no]
  · refine .orI₂ (.andI ?_ (.orI₂ hit))
    ipra_rw [eqb_of_eq hit]
    exact le_add_left _ _
  refine .orI₁ ?_
  ipra_rw [eqb_of_ne no,eqb_of_ne miss,add_zero,monus_zero]

private theorem residue_payment (z : SourceData) (p y c w : PTm n)
    (ok : Γ ⊢[PRAAx] valid z y) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (slots : Γ ⊢[PRAAx] le c (scalarAt z.placeCount y))
    (logs : Γ ⊢[PRAAx] le (num 100*scalarAt z.baseLogDen y) (scalarAt z.baseLogNum y)) :
    let u := ordinaryPrimeBit (scalarAt z.lifts y) p
    let K := scalarAt z.lifts y*(scalarAt z.baseLogDen y*scalarAt z.baseLogDen y)
    let X := inst2 (principal z) p y
    let Y := inst2 z.signed.neg p y
    Γ ⊢[PRAAx] le (K*(X*w)+Y*(u*w)) (K*(X*(u*w))+Y*w) := by
  dsimp only
  ipra_cases (residue_cases (scalarAt z.lifts y) p) as [keep,drop] with [ok,hp,hq,read,slots,logs]
  · ipra_rw [keep]
    ipra_le!
  have weaker := le_trans (b := num 100*scalarAt z.baseLogDen y)
    (a := one*scalarAt z.baseLogDen y) (by ipra_le!) logs
  have paid := pay_special z p y c one ok hp hq read slots weaker drop.andE₂
  ipra_rw [drop.andE₁]
  ipra_le 𝔞 w*sl paid

def ordinaryColumn (m : PTm 1) (w : PTm 2) :=
  ordinaryPrimeBit (scalarAt m (var 1)) (var 0)*w

variable {Δ : List (Fm PTm 1)}

private theorem residue_total (z : SourceData) (N c M L y : PTm 1)
    (ok : Δ ⊢[PRAAx] valid z y)
    (hq : Δ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Δ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (slots : Δ ⊢[PRAAx] le c (scalarAt z.placeCount y))
    (logs : Δ ⊢[PRAAx] le (num 100*scalarAt z.baseLogDen y) (scalarAt z.baseLogNum y)) :
    let w := column M L
    let u := ordinaryColumn z.lifts w
    let K := scalarAt z.lifts y*(scalarAt z.baseLogDen y*scalarAt z.baseLogDen y)
    Δ ⊢[PRAAx] le (K*classOne z w N y+ap2 (sumF (z.signed.neg*u)) N y)
      (K*classOne z u N y+ap2 (sumF (z.signed.neg*w)) N y) := by
  intro w u K
  refine le_congr (congrAdd (congrMul (.eqRefl K) (principal_fubini z w N y)) (.eqRefl _))
    (congrAdd (congrMul (.eqRefl K) (principal_fubini z u N y)) (.eqRefl _)) ?_
  dsimp only [K]
  ipra_sum_lin on N [_hi] with [ok,hq,read,slots,logs] using [subst_valid,subst_scalarAt]
  ipra_scope p sh Θ shifting [y,c]
  have weight : inst2 u p y' = ordinaryPrimeBit (scalarAt z.lifts y') p*inst2 w p y' := by
    simp only [u,ordinaryColumn,ordinaryPrimeBit,inst2,PTm.subst_mul,PTm.subst_monus,
      one,PTm.subst_succ,PTm.subst_zero,PTm.subst_add,subst_eqb,rem,subst_ap2,
      PTm.subst_pred,subst_scalarAt,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let a := scalarAt z.lifts y'*(scalarAt z.baseLogDen y'*scalarAt z.baseLogDen y')
  let X := inst2 (principal z) p y'
  let Y := inst2 z.signed.neg p y'
  change Θ ⊢[PRAAx] le (a*(X*inst2 w p y')+Y*inst2 u p y') (a*(X*inst2 u p y')+Y*inst2 w p y')
  rw [weight]
  ipra_cases (isP_01 p) as [off,on] with [ok,hq,read,slots,logs]
  · ipra_scope _ _ Ξ
    have hz : Ξ ⊢[PRAAx] inst2 w p y' ≐ zero := by
      simp only [w,column,inst2,TerminalGainWeight.subst_log,subst_scalarAt,Syn.subst_var,
        Matrix.cons_val_zero,Matrix.cons_val_one]
      unfold TerminalGainWeight.log
      exact mul_eq_zero_of_left off
    ipra_rw [hz]
    ipra_le!
  exact residue_payment z p y' c' (inst2 w p y') ok (prime_of_isP on) hq read slots logs

theorem unit_special_primes (q : Request) (B M L : PTm 1)
    (guard : Δ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (pos : Δ ⊢[PRAAx] le one B) :
    let z := principalData q q.tailOrder B
    let w := column M L
    let u := ordinaryColumn z.lifts w
    let K := z.lifts*(z.baseLogDen*z.baseLogDen)
    Δ ⊢[PRAAx] le (K*classOne z w z.far (var 0)+unitLoss z u z.far)
      (K*classOne z u z.far (var 0)+unitLoss z w z.far) := by
  intro z w u K
  let s := q.movingInputs
  let x := cutoffCoordinate
  let t := movingOrder q.tailOrder
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have large := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have pr := cofinal_margin s x t B (fieldPrime s t) src.andE₁ src.andE₂ large pos
  have hq : Δ ⊢[PRAAx] le two q.movingInputs.leftModulus := by rw [query_modulus q]; ipra_le!
  have h := residue_total z z.far (totalPlaceCount x) M L (var 0) pr.andE₁
  simp only [at_variable] at h
  exact h hq (fibre_read s.leftModulus x) (slots_le_places s x t B (fieldPrime s t) src.andE₁.andE₁) pr.andE₂

#print axioms unit_special_primes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
