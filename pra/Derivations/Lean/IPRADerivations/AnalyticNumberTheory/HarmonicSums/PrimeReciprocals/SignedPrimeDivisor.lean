import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.PrimeFactorDigits
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDominance
import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicBinaryLength

/-! # A signed prime budget from a single positive denominator

Bounding D by 2^B prices its valuation row by 2B for every prime
cutoff. No harmonic refinement up to D itself is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 730000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRootSchedule (binary_length_correct)
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.SignedBlocks (subst_zle)
open FactorVector (digits digits_succ digits_bound subst_digits subst_val)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalDeterminantProduct (weighted_value)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalGainWeight (column column_reads log reads)
open Valuation (val isP)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def valuationRow (D : PTm 1) := ZB.ofNat (val (var 0) (scalarAt D (var 1)))

theorem valuation_at (D : PTm 1) (p x : PTm n) :
    (valuationRow D).val p x = ZT.ofNat (val p (scalarAt D x)) := by
  simp only [valuationRow,ZB.ofNat,ZB.val,inst2,subst_val,subst_scalarAt,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,PTm.subst_zero,ZT.ofNat]

private theorem sum_step (D : PTm 1) (w : PTm 2) (i x M L : PTm n)
    (ih : Γ ⊢[PRAAx] zle ((weighted (valuationRow D) w).sum i x)
      (ZT.ofNat (fact L*digits i (scalarAt D x))))
    (h : Γ ⊢[PRAAx] inst2 w i x ≐ log M L i) :
    Γ ⊢[PRAAx] zle ((weighted (valuationRow D) w).sum (succ i) x)
      (ZT.ofNat (fact L*digits (succ i) (scalarAt D x))) := by
  have cost := mul_le_mul_left (isP i*val i (scalarAt D x))
    (HarmonicBinaryLength.log_num_le_cutoff (Γ := Γ) M (fact L) i _ (binary_length_correct i).andE₁)
  refine zle_of_comb (zsl ih+sl cost) ?_ (by znn)
  simp only [zsl_def,sl_def,ZB.toZ_sum_succ,weighted_value,valuation_at,ZT.toZ_mul,ZT.toZ_ofNat,
    Q.mk_mul,map_mul,natEq h,natEq (digits_succ (Γ := Γ) i (scalarAt D x))]
  ipra_close [log,GRH.PrimeRemainderHarmonicBound.logNum,HarmonicDyadic.harmonicLogNumerator]

theorem weighted_valuation (D : PTm 1) (w : PTm 2) (N x M L : PTm n)
    (h : Γ ⊢[PRAAx] reads w M L N x) :
    Γ ⊢[PRAAx] zle ((weighted (valuationRow D) w).sum N x)
      (ZT.ofNat (fact L*digits N (scalarAt D x))) := by
  ipra_induct_upto N using [subst_zle,ZB.subst_sum,ZT.subst_ofNat,subst_digits,subst_scalarAt,fact]
  · refine zle_of_comb 0 ?_ (by znn)
    ipra_close [ZB.toZ_sum_zero,digits,natEq (sum_zero (Γ := Γ) FactorVector.digitBody (scalarAt D x))]
  ipra_step [ih,hi] using [subst_zle,ZB.subst_sum,ZT.subst_ofNat,subst_digits,subst_scalarAt,fact]
  exact sum_step D w (var 0) (Syn.shift x) (Syn.shift M) (Syn.shift L) ih
    (h.allOpen.wk.wk.impE hi)

variable {Δ : List (Fm PTm 1)} {s : Scale} {D M L B β : PTm 1}

theorem valuation_price (hw : s.w = column M L)
    (hd : Δ ⊢[PRAAx] le one D) (cap : Δ ⊢[PRAAx] le D (pw two B))
    (pay : Δ ⊢[PRAAx] le (s.U*fact L*(B+B)) (s.c*β)) :
    Δ ⊢[PRAAx] bound s (ZT.ofNat zero) (valuationRow D) (ZT.ofNat β) := by
  have logs := column_reads (Γ := Δ) M L s.N (var 0)
  rw [at_variable,at_variable,← hw] at logs
  have mass := weighted_valuation D s.w s.N (var 0) M L logs
  rw [at_variable] at mass
  have size := digits_bound s.N D B hd cap
  unfold bound total
  ipra_zle 𝔞 (s.K*s.U)*zsl mass + 𝔞 (s.K*s.U*fact L)*sl size + 𝔞 s.K*sl pay

#print axioms valuation_price

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
