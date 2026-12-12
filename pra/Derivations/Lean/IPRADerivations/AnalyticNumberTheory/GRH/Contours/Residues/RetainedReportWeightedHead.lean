import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedReportChargeOrder
import IPRADerivations.Analysis.Series.Harmonic.RationalHarmonicDyadicUpper

/-! Exact weighting of the literal head below the report smoothing transition. -/

set_option autoImplicit false
set_option maxHeartbeats 780000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportWeightedHead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S hB inst2_h)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (dvd_fact)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open GaussianCoefficientNameBounds (unit)
open RetainedLeftBinWeights (weightNumerator subst_weightNumerator weightDenominator)
open RetainedLeftCommonCharge (chargeBody chargeNumerator charge_body_at subst_chargeNumerator)
open RetainedLeftWeightedScore (weightedChargeBody weighted_charge_at)
open RetainedReportChargeOrder (rounded_charge_mono)
open OneSidedReportScaleTerms (reportHT reportLT)
open RetainedCrossedRootReportScale (report_width_squared report_smoothing_guards report_dyadic_guards)
open RetainedReportChargeDyadic (transition_charge_at_report_clock)
open Products (fact)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The exact original summands for indices strictly below the transition `H`. -/
def headMass (q J H : PTm n) : PTm n :=
  ap2 (sumF (weightedChargeBody chargeBody)) H (pairT (pairT J H) q)

def weightBody : PTm 2 := weightNumerator (fstT (var 1)) (sndT (var 1)) (var 0)

theorem weight_body_at (J H i : PTm n) :
    Γ ⊢[PRAAx] inst2 weightBody i (pairT J H) ≐ weightNumerator J H i := by
  simp only [weightBody,inst2,subst_weightNumerator,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_congr (weightNumerator (var 0) (var 1) (var 2) : PTm 3)
    with [fst_pair J H,snd_pair J H,.eqRefl i] using [subst_weightNumerator]

private theorem below_weight (J H j : PTm n) (hj : Γ ⊢[PRAAx] le one j) (hh : Γ ⊢[PRAAx] lt j H)
    (hJ : Γ ⊢[PRAAx] le j J) :
    Γ ⊢[PRAAx] weightNumerator J H j ≐ (two*fact (succ J))*quo (fact (succ J)) j := by
  let F := fact (succ J)
  let q := quo F j
  have p := Common.pos_of_one_le hj
  have clear : Γ ⊢[PRAAx] F ≐ j*q :=
    eq_of_dvd' p (dvd_congr_left p.eqSymm (dvd_fact (le_congr p (.eqRefl _) (by ipra_le! with [hJ]))))
  have rhs : Γ ⊢[PRAAx] two*weightDenominator J ≐ j*((two*F)*q) := by
    dsimp only [weightDenominator, F]
    exact (by ipra_ring : Γ ⊢[PRAAx] two*(F*F) ≐ (two*F)*F).eqTrans
      ((congrMul (.eqRefl (two*F)) clear).eqTrans (by ipra_ring))
  exact Common.mul_cancel_eq p ((RetainedLeftBinWeights.weight_numerator_below J H j hj hh hJ).eqTrans rhs)

/-- The original head weight is the zero-bin weight plus its exact harmonic sum. -/
theorem head_weight_exact_before (J H N : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hH : Γ ⊢[PRAAx] le N H) (hJ : Γ ⊢[PRAAx] le N (succ J)) :
    Γ ⊢[PRAAx] ap2 (sumF weightBody) N (pairT J H) ≐
      num 8*weightDenominator J+(two*fact (succ J))*S (pred N) (fact (succ J)) := by
  let F := fact (succ J)
  let M := pred N
  let x := pairT J H
  have hs : Γ ⊢[PRAAx] N ≐ succ M := Common.pos_of_one_le hN
  have splitAt : Γ ⊢[PRAAx] N ≐ one+M := by
    ipra_rw [hs]
    ipra_ring
  have base : Γ ⊢[PRAAx] ap2 (sumF weightBody) one x ≐ num 8*weightDenominator J :=
    (sum_singleton weightBody x).eqTrans ((weight_body_at J H zero).eqTrans
      (RetainedLeftBinWeights.weight_numerator_at_zero J H zero (.eqRefl _)))
  refine (congrAp2 (sumF weightBody) splitAt (.eqRefl x)).eqTrans ((sum_split weightBody one M x).eqTrans (congrAdd base ?_))
  refine sum_scale_bounded (offB weightBody) hB M (two*F) F (pairT one x) ?_
  ipra_enter [hin] with [hs' := hs, up := hJ, hH' := hH] using [Fm.subst_eq, PTm.subst_succ, subst_le]
  let j := succ (var 0 : PTm (n+1))
  have jForm : lt (var 0) (Syn.shift M) :: Γ.map Fm.shift ⊢[PRAAx] one+var 0 ≐ j := by
    dsimp only [j]
    ipra_ring
  have read := (inst2_offB_pair weightBody (var 0) one (pairT (Syn.shift J) (Syn.shift H))).eqTrans
    ((congrInst2 weightBody jForm (.eqRefl _)).eqTrans ((weight_body_at (Syn.shift J) (Syn.shift H) j).eqTrans
      (below_weight (Syn.shift J) (Syn.shift H) j (by ipra_pos)
        (by ipra_le! with [hin, hs', hH'] using [j, Syn.shift])
        (by ipra_le! with [hin, hs', up] using [j, Syn.shift]))))
  rw [inst2_h]
  simpa only [j,F,x,Syn.shift,subst_pairT,PTm.subst_mul,Products.fact,subst_ap2,PTm.subst_succ,
    PTm.subst_zero,one,two] using read

theorem head_weight_exact (J H : PTm n) (hh : Γ ⊢[PRAAx] le one H) (hJ : Γ ⊢[PRAAx] le H (succ J)) :
    Γ ⊢[PRAAx] ap2 (sumF weightBody) H (pairT J H) ≐ num 8*weightDenominator J+(two*fact (succ J))*S (pred H) (fact (succ J)) :=
  head_weight_exact_before J H H hh (le_refl H) hJ

/-- Upper bound for the original weight through any positive cutoff at or below the transition. -/
theorem head_weight_before_le (J H N r : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hJ : Γ ⊢[PRAAx] le N (succ J))
    (hH : Γ ⊢[PRAAx] le N H) (hr : Γ ⊢[PRAAx] le H (unit r)) :
    Γ ⊢[PRAAx] le (ap2 (sumF weightBody) N (pairT J H)) ((num 10+two*r)*weightDenominator J) := by
  have pr : Γ ⊢[PRAAx] le (pred N) N := le_congr (.eqRefl _) (Common.pos_of_one_le hN).eqSymm (le_succ_self _)
  have mass := RationalHarmonicDyadicUpper.upper (pred N) r (fact (succ J)) (le_trans pr (le_trans hH hr))
  ipra_le! with [head_weight_exact_before J H N hN hH hJ, mul_le_mul_left (two*fact (succ J)) mass]
    using [weightDenominator]

private theorem head_le_transition (q J H : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le (headMass q J H) (chargeNumerator q H*ap2 (sumF weightBody) H (pairT J H)) := by
  let T := weightedChargeBody chargeBody
  have compare := sum_scaled_le_weighted_pair (Γ := Γ) T weightBody weightBody one (chargeNumerator q H) zero
    (pairT (pairT J H) q) (pairT J H) (pairT J H) H
  refine le_congr (one_mul _) ((congrAdd (.eqRefl _) (zero_mul _)).eqTrans (add_zero _)) (compare ?_)
  ipra_enter [hi] with [hq] using [subst_pairT, subst_chargeNumerator, one, PTm.subst_succ, PTm.subst_zero]
  let i : PTm (n+1) := var 0
  let J' := Syn.shift J
  let H' := Syn.shift H
  let q' := Syn.shift q
  have atC := mul_le_mul_left (weightNumerator J' H' i) (rounded_charge_mono q' i H' hq (le_of_lt hi))
  have left := (weighted_charge_at (Γ := lt i H' :: Γ.map Fm.shift) chargeBody J' H' q' i).eqTrans
    (congrMul (.eqRefl _) (charge_body_at q' i))
  have right := weight_body_at (Γ := lt i H' :: Γ.map Fm.shift) J' H' i
  ipra_le! with [atC, left, right] using [T, J', H', q', Syn.shift]

/-- The weighted head is bounded by the transition charge times the original harmonic head weight. -/
theorem weighted_head_le (q J H r : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hh : Γ ⊢[PRAAx] le one H) (hJ : Γ ⊢[PRAAx] le H (succ J)) (hr : Γ ⊢[PRAAx] le H (unit r)) :
    Γ ⊢[PRAAx] le (headMass q J H) (((num 10+two*r)*weightDenominator J)*chargeNumerator q H) := by
  ipra_le! with [head_le_transition q J H hq, head_weight_before_le J H H r hh hJ (le_refl H) hr]

/-- The report width fits the prescribed half-clock dyadic bound. -/
theorem report_head_clock (n₀ y : PTm n) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hyn : Γ ⊢[PRAAx] le y (two*n₀)) :
    let H := reportHT y
    let T := reportLT n₀
    let r := succ (quo T two)
    Γ ⊢[PRAAx] le H (unit r) ⋏ le (two*r) (T+two) := by
  intro H T r
  have hTwo : Γ ⊢[PRAAx] two ≐ succ one := .eqRefl _
  have upperExponent : Γ ⊢[PRAAx] le (two*r) (T+two) := by
    ipra_le! with [Division.mul_quo_le (x := T) hTwo] using [r]
  have width : Γ ⊢[PRAAx] le (H*H) (two*y) := Common.mul_cancel_le (c := num 100) (by ipra_pos)
    (le_trans (report_width_squared y hy).andE₂ (by ipra_le!))
  have h1 : Γ ⊢[PRAAx] le (H*H) (unit (succ T)) := le_trans width
    (le_congr (.eqRefl _) ((mul_comm _ _).eqTrans (pw_succ two T).eqSymm)
      (mul_le_mul_left two (report_dyadic_guards n₀ y hy hyn).andE₂.andE₁))
  have sqForm : Γ ⊢[PRAAx] unit (two*r) ≐ unit r*unit r :=
    (congrAp2 powF (mul_comm _ _) (.eqRefl two)).eqTrans ((pw_pow two r two).eqSymm.eqTrans (Common.pw_two (unit r)))
  have square : Γ ⊢[PRAAx] le (H*H) (unit r*unit r) :=
    le_trans h1 (le_congr (.eqRefl _) sqForm (pw_le_pw_exp Common.one_le_two (Division.lt_mul_succ_quo (x := T) hTwo)))
  exact .andI (LeanProofs.IPRA.AnalyticNumberTheory.PowerCleared.pw_le_cancel
    (le_congr (Common.pw_two H).eqSymm (Common.pw_two (unit r)).eqSymm square)) upperExponent

/-- The exact weighted head bound at the report's width and binary clock. -/
theorem weighted_head_at_report_clock (q n₀ y J : PTm n) (hn : Γ ⊢[PRAAx] le (num 100) n₀)
    (hy : Γ ⊢[PRAAx] le (num 100) y) (hyn : Γ ⊢[PRAAx] le y (two*n₀))
    (hq : Γ ⊢[PRAAx] le one q) (hqn : Γ ⊢[PRAAx] le q n₀)
    (hJ : Γ ⊢[PRAAx] le (reportHT y) (succ J)) :
    let H := reportHT y
    let T := reportLT n₀
    Γ ⊢[PRAAx] le (headMass q J H) (((num 12+T)*weightDenominator J)*(num 48*T+two)) := by
  intro H T
  ipra_rcases report_head_clock n₀ y hy hyn as ⟨hr, upperExponent⟩
  have head := weighted_head_le q J H (succ (quo (reportLT n₀) two)) hq (report_smoothing_guards y hy).andE₁ hJ hr
  have tr : Γ ⊢[PRAAx] le (chargeNumerator q H) (num 48*T+two) :=
    transition_charge_at_report_clock q n₀ y hn hy hyn hq hqn
  ipra_le! with [head, upperExponent, tr] using [T]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportWeightedHead
