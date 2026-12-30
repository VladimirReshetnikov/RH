import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalCutoffLoss
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryAllowancePlaces

/-! # A weighted cutoff for the pair of principal and loss sums

After clearing denominators let g pay for the principal sum and d
multiply the loss. The factor (N−p)₊ then gives a test depending on
the ratio of those two coefficients. The mask keeps only the primes
for which this local test fails. -/

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 45600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra

open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP_01 prime_of_isP)
open LeanProofs.IPRA.Signum (sg sg_zero)
open OrdinaryInvolutionBounded (principal_fubini)
open Primes (prime)
open Products (fact)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open TerminalGainWeight (column)
open TerminalOriginalGainTranspose (classOne)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeExponent.SourceData (subst_liftMultiplier)
open TerminalOriginalPrimeLoss (liftMultiplier)
open TerminalStandardTail (valid subst_valid)

variable {n : ℕ} {Γ : List (Fm PTm n)} (z : SourceData)

def cutoffWeight (p y d : PTm n) :=
  let N := scalarAt z.far y
  let L := scalarAt z.baseLogNum y
  d*N*scalarAt z.placeCount y*(L*L)*liftMultiplier (scalarAt z.lifts y) p

def cutoffBit (p y c g d : PTm n) :=
  sg (monus (g*monus (scalarAt z.far y) p*c) (cutoffWeight z p y d))

theorem pay_weighted_cutoff (p y c g d : PTm n)
    (ok : Γ ⊢[PRAAx] valid z y) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y)
    (near : Γ ⊢[PRAAx] le (g*monus (scalarAt z.far y) p*c) (cutoffWeight z p y d)) :
    Γ ⊢[PRAAx] le (g*inst2 (principal z) p y) (d*inst2 z.signed.neg p y) := by
  ipra_cases (small_or_zero z p y ok hp) as [chosen,off] with [ok,hp,hq,read,near]
  · let N := scalarAt z.far y
    let a := scalarAt z.near y*scalarAt z.base y
    have pos := le_trans Common.one_le_two hp.andE₁
    have high := cutoff_principal z p y c ok hp.andE₁ hq read
    have low := small_loss z p y pos chosen
    unfold valid at ok
    have hN := le_trans ok.andE₂.andE₁ ok.andE₂.andE₂.andE₁
    apply Common.mul_cancel_le (Common.one_le_mul _ _ pos hN)
    ipra_le [N,a,cutoffWeight] 𝔞 g*sl high + 𝔞 (num 4*fact N*a)*sl near
      with 𝔞 (N*d)*natEq low
  ipra_rw [off.andE₁]
  ipra_le!

private theorem cutoff_payment (p y c g d w : PTm n)
    (ok : Γ ⊢[PRAAx] valid z y) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Γ ⊢[PRAAx] scalarAt z.conductor y ≐ c*scalarAt z.modulus y) :
    let u := cutoffBit z p y c g d
    let X := inst2 (principal z) p y
    let Y := inst2 z.signed.neg p y
    Γ ⊢[PRAAx] le (g*(X*w)+d*(Y*(u*w))) (g*(X*(u*w))+d*(Y*w)) := by
  dsimp only [cutoffBit]
  let A := g*monus (scalarAt z.far y) p*c
  let D := cutoffWeight z p y d
  ipra_cases (lt_or_le D A) as [keep,drop] with [ok,hp,hq,read]
  · ipra_rw [Common.sg_of_one_le (Common.one_le_monus_of_lt _ _ keep)]
    ipra_le!
  have paid := pay_weighted_cutoff z p y c g d ok hp hq read drop
  have off : _ ⊢[PRAAx] sg (monus A D) ≐ zero :=
    (congrMonus (.eqRefl _) (congrMonus (.eqRefl _) drop)).eqTrans sg_zero
  ipra_rw [off]
  ipra_le 𝔞 w*sl paid

def cutoffColumn (c g d : PTm 1) (w : PTm 2) :=
  cutoffBit z (var 0) (var 1) (scalarAt c (var 1)) (scalarAt g (var 1)) (scalarAt d (var 1))*w

theorem weighted_cutoff_total {Δ : List (Fm PTm 1)} (N c g d B L y : PTm 1)
    (ok : Δ ⊢[PRAAx] valid z y)
    (hq : Δ ⊢[PRAAx] le two (scalarAt z.modulus y))
    (read : Δ ⊢[PRAAx] scalarAt z.conductor y ≐ scalarAt c y*scalarAt z.modulus y) :
    let w := column B L
    let u := cutoffColumn z c g d w
    let a := scalarAt g y
    let b := scalarAt d y
    Δ ⊢[PRAAx] le (a*classOne z w N y+b*ap2 (sumF (z.signed.neg*u)) N y)
      (a*classOne z u N y+b*ap2 (sumF (z.signed.neg*w)) N y) := by
  intro w u a b
  refine le_congr (congrAdd (congrMul (.eqRefl a) (principal_fubini z w N y)) (.eqRefl _))
    (congrAdd (congrMul (.eqRefl a) (principal_fubini z u N y)) (.eqRefl _)) ?_
  dsimp only [a,b]
  ipra_sum_lin on N [_hi] with [ok,hq,read] using [subst_valid,subst_scalarAt]
  ipra_scope p sh Θ shifting [y]
  let g' := scalarAt g y'
  let d' := scalarAt d y'
  let c' := scalarAt c y'
  have weight : inst2 u p y' = cutoffBit z p y' c' g' d'*inst2 w p y' := by
    simp only [u,cutoffColumn,cutoffBit,cutoffWeight,g',d',c',inst2,sg,PTm.subst_mul,
      PTm.subst_monus,PTm.subst_succ,PTm.subst_zero,subst_scalarAt,subst_liftMultiplier,
      Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  let X := inst2 (principal z) p y'
  let Y := inst2 z.signed.neg p y'
  change Θ ⊢[PRAAx] le (g'*(X*inst2 w p y')+d'*(Y*inst2 u p y'))
    (g'*(X*inst2 u p y')+d'*(Y*inst2 w p y'))
  rw [weight]
  ipra_cases (isP_01 p) as [off,on] with [ok,hq,read]
  · ipra_scope _ _ Ξ
    have hz : Ξ ⊢[PRAAx] inst2 w p y' ≐ zero := by
      simp only [w,column,inst2,TerminalGainWeight.subst_log,subst_scalarAt,Syn.subst_var,
        Matrix.cons_val_zero,Matrix.cons_val_one]
      unfold TerminalGainWeight.log
      exact mul_eq_zero_of_left off
    ipra_rw [hz]
    ipra_le!
  exact cutoff_payment z p y' c' g' d' (inst2 w p y') ok (prime_of_isP on) hq read

#print axioms pay_weighted_cutoff
#print axioms weighted_cutoff_total

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
