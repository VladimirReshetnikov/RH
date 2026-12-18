import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeDivisor
import IPRADerivations.Foundations.SignedWeightedNatural

/-! # A dyadic error at each prime

After clearing by c, a local allowance of 2^(-p) becomes the integer
part of c/2^p. Even before the archimedean scale is chosen, the whole
weighted sum costs at most two units. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedWeightedNatural (signed_nat_val)
open GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GRH.TerminalDeterminantProduct (weighted_value)
open GRH.TerminalGainFold (weighted)
open GRH.TerminalGainPrice (at_variable)
open GRH.TerminalGainWeight (column column_reads log reads)
open Products (fact)
open SignedBlocks (subst_zle)
open Valuation (isP isP_01 lt_pw)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dyadicRow (c : PTm 1) := ZB.ofNat (quo (scalarAt c (var 1)) (pw two (var 0)))

theorem dyadic_at (c : PTm 1) (i x : PTm n) :
    (dyadicRow c).val i x = ZT.ofNat (quo (scalarAt c x) (pw two i)) := by
  rw [dyadicRow,signed_nat_val]
  simp only [inst2,quo,pw,subst_ap2,subst_scalarAt,Syn.subst_var,two,one,PTm.subst_succ,
    PTm.subst_zero,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem half_quotient (c i : PTm n) :
    Γ ⊢[PRAAx] le (two*quo c (pw two (succ i))) (quo c (pw two i)) := by
  apply Division.le_quo_of_mul_le (Common.pos_of_one_le (pw_one_le Common.one_le_two _))
  have h := Division.mul_quo_le (Γ := Γ) (x := c)
    (Common.pos_of_one_le (pw_one_le Common.one_le_two (succ i)))
  exact le_congr (congrMul (pw_succ two i) (.eqRefl _) |>.eqTrans (mul_assoc _ _ _)) (.eqRefl _) h

theorem log_le_linear (M L i : PTm n) : Γ ⊢[PRAAx] le (log M L i) (i*fact L) := by
  have cap := HarmonicBinaryLength.log_num_le_cutoff (Γ := Γ) M (fact L) i i
    (le_trans (le_succ_self _) (lt_pw (le_refl two) i))
  have mask : Γ ⊢[PRAAx] le (isP i) one := by
    ipra_cases isP_01 i as [off,on]
    · exact le_congr off.eqSymm (.eqRefl _) (zero_le _)
    exact le_congr on.eqSymm (.eqRefl _) (le_refl _)
  exact le_congr (.eqRefl _) (one_mul _) (Common.mul_le_mul mask cap)

theorem dyadic_step (c : PTm 1) (w : PTm 2) (i x M L : PTm n)
    (ih : Γ ⊢[PRAAx] zle ((weighted (dyadicRow c) w).sum i x +
      ZT.ofNat (two*succ i*quo (scalarAt c x) (pw two i)*fact L))
      (ZT.ofNat (two*scalarAt c x*fact L)))
    (h : Γ ⊢[PRAAx] inst2 w i x ≐ log M L i) :
    Γ ⊢[PRAAx] zle ((weighted (dyadicRow c) w).sum (succ i) x +
      ZT.ofNat (two*succ (succ i)*quo (scalarAt c x) (pw two (succ i))*fact L))
      (ZT.ofNat (two*scalarAt c x*fact L)) := by
  have cost := mul_le_mul_right (quo (scalarAt c x) (pw two i)) (log_le_linear (Γ := Γ) M L i)
  have tail := mul_le_mul_left (succ (succ i)*fact L) (half_quotient (Γ := Γ) (scalarAt c x) i)
  refine zle_of_comb (zsl ih+sl cost+sl tail) ?_ (by znn)
  simp only [zsl_def,sl_def,ZT.toZ_add,ZB.toZ_sum_succ,weighted_value,dyadic_at,natEq h,
    ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ipra_close [natEq h]

theorem dyadic_sum (c : PTm 1) (w : PTm 2) (N x M L : PTm n)
    (h : Γ ⊢[PRAAx] reads w M L N x) :
    Γ ⊢[PRAAx] zle ((weighted (dyadicRow c) w).sum N x +
      ZT.ofNat (two*succ N*quo (scalarAt c x) (pw two N)*fact L))
      (ZT.ofNat (two*scalarAt c x*fact L)) := by
  ipra_induct_upto N using [subst_zle,ZB.subst_sum,ZT.subst_ofNat,ZT.subst_add,subst_scalarAt,
    fact,quo,pw,InductTactics.ztShift]
  · have hq := Division.quo_le_self (Γ := Γ) (x := scalarAt c x)
      (Common.pos_of_one_le (pw_one_le Common.one_le_two zero))
    refine zle_of_comb (𝔞 (two*fact L)*sl hq) ?_ (by znn)
    ipra_close [ZB.toZ_sum_zero,quo,pw]
  ipra_step [ih,hi] using [subst_zle,ZB.subst_sum,ZT.subst_ofNat,ZT.subst_add,subst_scalarAt,
    fact,quo,pw,InductTactics.ztShift]
  exact dyadic_step c w (var 0) (Syn.shift x) (Syn.shift M) (Syn.shift L) ih
    (h.allOpen.wk.wk.impE hi)

variable {Δ : List (Fm PTm 1)} {s : Scale} {M L : PTm 1}

theorem dyadic_price (hw : s.w = column M L) (hf : s.F = fact L) :
    Δ ⊢[PRAAx] bound s (ZT.ofNat zero) (dyadicRow s.c) (ZT.ofNat (two*(s.U*s.F))) := by
  have h := column_reads (Γ := Δ) M L s.N (var 0)
  rw [at_variable,at_variable,← hw] at h
  have t := dyadic_sum s.c s.w _ _ _ _ h
  rw [at_variable,← hf] at t
  unfold bound total
  ipra_zle 𝔞 (s.K*s.U)*(zsl t+sl (zero_le (two*succ s.N*quo s.c (pw two s.N)*s.F)))

#print axioms half_quotient
#print axioms dyadic_price

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
