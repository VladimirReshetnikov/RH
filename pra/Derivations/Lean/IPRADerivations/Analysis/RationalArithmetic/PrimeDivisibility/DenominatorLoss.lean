import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Agreement
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector
import IPRADerivations.Combinatorics.LegendreDigits
import IPRADerivations.Core.SumLemmas
import IPRADerivations.Core.LogicTactics

/-! # Precision lost to the denominator of a rational multiplier

The valuation of the denominator bounds the loss. For a family of
multipliers the sum of their denominator orders covers each one. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationAdd (le_val_of_dvd dvd_of_le_val)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_mul not_dvd_one val_zero_of_not_dvd)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_mul' gcd_greatest' dvd_trans')
open LeanProofs.IPRA.Combinatorics.LegendreDigits (pos_mul')
open RationalNormalForm (wellFormed denominator_positive absolute_scale_right)
open RationalArithmetic (multiply productDenominator product_denominator_positive multiply_guard)
open RationalAlgebra (add_congr multiply_commutative multiply_add multiply_negative)
open RationalSupMetric (denominatorOf numeratorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lose_denominator (p k v D X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hd : Γ ⊢[PRAAx] le one D) (hv : Γ ⊢[PRAAx] le (val p D) v)
    (h : Γ ⊢[PRAAx] dvd (pw p (k+v)) (D*X)) :
    Γ ⊢[PRAAx] dvd (pw p k) X := by
  ipra_cases (zero_or_succ X) as [z,hx] with [hp,hd,hv,h]
  · exact dvd_congr z.eqSymm (rem_zero _)
  · have d := Common.pos_of_one_le hd
    have a := le_val_of_dvd hp.andE₁ (pos_mul' d hx) h
    have b := le_congr (.eqRefl _) (val_mul hp d hx) a
    exact dvd_of_le_val hp.andE₁ (by ipra_le sl b + sl hv)

theorem positive_order_integral (p k x : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] wellFormed x)
    (h : Γ ⊢[PRAAx] dvd (pw p (succ k)) (zabs (numeratorOf x))) :
    Γ ⊢[PRAAx] sDivisible p (succ k) x := by
  have pos := Common.pos_of_two_le hp.andE₁
  have h1 := WeightedMangoldt.pw_dvd_pw hp.andE₁ (Common.one_le_succ k)
  have h2 := dvd_trans' pos (pw_pos' pos _) (dvd_congr_left (pw_one _) h1) h
  refine .andI (.impI ?_) h
  have g := gcd_greatest' (b := denominatorOf x) pos.wk h2.wk Prf.hyp0
  exact .botE _ (.impE (not_dvd_one hp.andE₁.wk) (dvd_congr hw.andE₂.andE₂.wk g))

#print axioms lose_denominator
#print axioms positive_order_integral

theorem divisible_times_weight (p k v x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hx : Γ ⊢[PRAAx] le (val p (denominatorOf x)) v)
    (hy : Γ ⊢[PRAAx] sDivisible p (succ k+v) y) :
    Γ ⊢[PRAAx] sDivisible p (succ k) (multiply x y) := by
  let D := productDenominator x y
  let z := multiply x y
  have a := Common.pos_of_one_le (denominator_positive (Γ := Γ) x)
  have b := Common.pos_of_one_le (denominator_positive (Γ := Γ) y)
  have e : Γ ⊢[PRAAx] val p D ≐ val p (denominatorOf x) :=
    (val_mul hp a b).eqTrans ((congrAdd (.eqRefl _) (val_zero_of_not_dvd hp.andE₁ b hy.andE₁)).eqTrans
      (add_zero _))
  refine positive_order_integral p k z hp (multiply_guard _ _) ?_
  apply lose_denominator p (succ k) v D _ hp (product_denominator_positive _ _)
    (le_congr e.eqSymm (.eqRefl _) hx)
  have pos := pw_pos' (Common.pos_of_two_le hp.andE₁) (succ k+v)
  have hd := dvd_mul' pos (zabs (numeratorOf x)) hy.andE₂
  have h := dvd_congr ((mul_comm _ _).eqTrans (LeanProofs.IPRA.Foundations.GapDecision.zabs_mul _ _).eqSymm) hd
  have cross := zabs_congr (ZT.toZ_eq (RationalArithmetic.multiply_value (Γ := Γ) x y))
  exact dvd_congr ((absolute_scale_right _ _).eqSymm.eqTrans (cross.eqTrans
    ((absolute_scale_right _ _).eqTrans (mul_comm _ _)))) (dvd_mul' pos (denominatorOf z) h)

#print axioms divisible_times_weight

theorem weight_agreement (p k v a b w : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] le (val p (denominatorOf w)) v)
    (h : Γ ⊢[PRAAx] agreesAt p (succ k+v) a b) :
    Γ ⊢[PRAAx] agreesAt p (succ k) (multiply a w) (multiply w b) := by
  refine sDivisible_congr _ _ ?_ (divisible_times_weight _ _ _ _ _ hp hw h)
  exact (multiply_add _ _ _).eqTrans
    (add_congr (multiply_commutative _ _) (multiply_negative _ _))

def denominatorOrders (p : PTm 1) (F : PTm 2) : PTm 2 :=
  val (inst1 p (var 1)) (denominatorOf F)

def guardDigits (p : PTm 1) (F : PTm 2) (J : PTm 1) :=
  ap2 (sumF (denominatorOrders p F)) J (var 0 : PTm 1)

theorem guard_covers {Δ : List (Fm PTm 1)} (p : PTm 1) (F : PTm 2) (J j : PTm 1)
    (hj : Δ ⊢[PRAAx] lt j J) :
    Δ ⊢[PRAAx] le (val p (denominatorOf (inst2 F j (var 0)))) (guardDigits p F J) := by
  have h := term_le_sum (denominatorOrders p F) (x := var 0) hj
  rw [denominatorOrders,inst2,FactorVector.subst_val,subst_inst1,Syn.subst_var,
    RationalSupMetric.subst_denominatorOf] at h
  simp only [Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var] at h
  exact h

#print axioms weight_agreement
#print axioms guard_covers

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
