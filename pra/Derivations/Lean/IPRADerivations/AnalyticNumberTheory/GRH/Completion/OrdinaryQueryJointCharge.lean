import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryVolumeMinimum
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSplitBudget

/-! # The joint charge is independent of both multipliers

Combine the actual volume row with one copy of the actual gamma
row per auxiliary column. All multiplier terms cancel before the
prime sum, leaving the threshold, the index and the norm valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm

open_ipra


open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeValuation (value subst_value one_value)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open SignedPrimeHeight (normColumn normColumn_at combine_at)
open TerminalCorrectedGram (Data)
open TerminalDeterminantProduct (thresholdRow)
open TerminalEmbeddingSource (fees)
open TerminalGainPrice (at_variable)
open TerminalIndexTable (row subst_row)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)} (z : SourceData) (P τ d r : PTm 1)

private def jointTerm (e Q : PTm 1) : ZT 2 :=
  let i : PTm 2 := var 0
  let x : PTm 2 := var 1
  ZT.ofNat two*(ZT.ofNat (Syn.shift (e*P*r))*(thresholdRow z).val i x) -
    ZT.ofNat two*ZT.ofNat (Syn.shift e*row z P (τ*d) i x) - value i (Syn.shift Q)

def jointCharge (e Q : PTm 1) : ZB :=
  let f := jointTerm z P τ d r e Q
  ⟨f.pos,f.neg⟩

theorem joint_charge_at (e Q p : PTm 1) :
    (jointCharge z P τ d r e Q).val p (var 0) =
      ZT.ofNat two*(ZT.ofNat (e*P*r)*(thresholdRow z).val p (var 0)) -
        ZT.ofNat two*ZT.ofNat (e*row z P (τ*d) p (var 0)) - value p Q := by
  change (jointTerm z P τ d r e Q).subst ![p,var 0] = _
  simp only [jointTerm,ZT.subst_sub,ZT.subst_mul,ZT.subst_ofNat,ZB.subst_val,subst_row,
    subst_value,PTm.subst_mul,subst_shift_unary,Syn.subst_var,Matrix.cons_val_zero,
    Matrix.cons_val_one,two,one,PTm.subst_succ,PTm.subst_zero]

def feeRow (e P : PTm 1) (G : ZB) (g : PTm 1) := fees (normColumn G g (e*P)) one e

theorem joint_charge_eq (a : Data 1) (G : ZB) (g v U p : PTm 1)
    (he : Γ ⊢[PRAAx] le one a.degree) :
    let V := exactVolume z P τ d r a G g v U
    let R := jointCharge z P τ d r a.degree (scalarPower U P)
    let A := feeRow a.degree P G g
    let B := feeRow a.degree P V v
    Γ ⊢[PRAAx] ZT.eq (R.val p (var 0)) ((SignedPrimeHeight.combine B A (a.auxiliary r)).val p (var 0)) := by
  intro V R A B
  have left := normColumn_at (Γ := Γ) G g (a.degree*P) a.degree p (var 0)
    (by rw [at_variable]; exact he)
  have right := normColumn_at (Γ := Γ) V v (a.degree*P) a.degree p (var 0)
    (by rw [at_variable]; exact he)
  have sum := combine_at (Δ := Γ) B A (a.auxiliary r) p (var 0)
  simp only [at_variable] at left right sum
  unfold R
  rw [joint_charge_at]
  unfold V at right
  rw [exact_volume_at] at right
  ipra_lc [A,B,V,feeRow] -ZT.toZ_eq sum - ZT.toZ_eq right - 𝔞 (a.auxiliary r)*ZT.toZ_eq left

theorem unit_fee_at (e P : PTm 1) (G : ZB) (p : PTm 1)
    (he : Γ ⊢[PRAAx] le one e) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] ZT.eq ((feeRow e P G scalarOne).val p (var 0)) (G.val p (var 0)) := by
  have read := normColumn_at (Γ := Γ) G scalarOne (e*P) e p (var 0) (by rw [at_variable]; exact he)
  simp only [at_variable] at read
  ipra_lc [feeRow] ZT.toZ_eq read + 𝔞 (e*P)*ZT.toZ_eq (one_value p hp).andE₂

#print axioms joint_charge_at
#print axioms joint_charge_eq
#print axioms unit_fee_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexNorm
