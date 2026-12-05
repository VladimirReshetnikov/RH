import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticDyadicTail
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! A finite Gaussian prefix with reciprocal decay on successive dyadic
scales. The bound also applies to rows weighted by a bounded multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianDyadicRowTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_den)
open GaussianRationalMetric (bounded subst_bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical)
open GaussianRationalHorner (positive_product)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_sub_cancel qsub_congr)
open GaussianRationalFiniteProduct (offset_at)
open GaussianScalarExponentialProductTail (sum_bound termsBounded)
open ComplexQuarticDyadicTail (geometricPathRows geometric_path_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- For the exponent gap of at least 1/b, advance b ordinary dyadic
scales for each new unit of tail precision. -/
def cutoff (b t : PTm n) : PTm n := unit (t*b)
ipra_subst cutoff [subst_unit,PTm.subst_mul]

def rowsAt (w : PTm 2) (x b A r : PTm n) : Fm PTm n :=
  let N := succ (var 0)
  .all (le (cutoff (Syn.shift b) (Syn.shift r)) N ⟶ bounded (inst2 w (var 0) (Syn.shift x))
    (Syn.shift A) (N*unit (Syn.shift r)))

ipra_subst rowsAt [subst_cutoff,subst_unit,Syn.subst_shift,Syn.shift_subst]

def rows (w : PTm 2) (x b A : PTm n) : Fm PTm n :=
  .all (rowsAt w (Syn.shift x) (Syn.shift b) (Syn.shift A) (var 0))

ipra_subst rows [subst_rowsAt,Syn.subst_shift,Syn.shift_subst]

theorem row_at (w : PTm 2) (x b A r i : PTm n) (h : Γ ⊢[PRAAx] rows w x b A)
    (hi : Γ ⊢[PRAAx] le (cutoff b r) (succ i)) :
    Γ ⊢[PRAAx] bounded (inst2 w i x) A (succ i*unit r) := by
  have level : Γ ⊢[PRAAx] rowsAt w x b A r := by
    simpa only [rows,subst_rowsAt,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using h.allE r
  have v := level.allE i
  simp only [Fm.subst_imp,subst_le,subst_cutoff,subst_unit,subst_bounded,subst_inst2,PTm.subst_mul,PTm.subst_succ,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at v
  exact v.impE hi

theorem window (w : PTm 2) (x b A M L r C : PTm n)
    (h : Γ ⊢[PRAAx] rows w x b A) (hM : Γ ⊢[PRAAx] le (cutoff b r) M) (hL : Γ ⊢[PRAAx] le L (C*M)) :
    Γ ⊢[PRAAx] bounded (sum (offB w) L (pairT M x)) (A*C) (unit r) := by
  have hB := positive_product _ _ (le_trans (unit_positive (r*b)) hM) (unit_positive r)
  have values : Γ ⊢[PRAAx] termsBounded (offB w) L (pairT M x) A (M*unit r) := by
    refine .allI (.impI ?_)
    simp only [Syn.shift,subst_pairT,PTm.subst_mul,subst_unit]
    let sh (t : PTm n) := Syn.shift t
    let i : PTm (n+1) := var 0
    let N := succ (sh M+i)
    let Δ := lt i (sh L) :: Γ.map Fm.shift
    have ht : Δ ⊢[PRAAx] le (cutoff (sh b) (sh r)) (sh M) := by
      simpa only [sh,Syn.shift,subst_cutoff] using (Order.shift_le hM).wk
    have valid : Δ ⊢[PRAAx] rows w (sh x) (sh b) (sh A) := by
      simpa only [sh,Fm.shift,Syn.shift,subst_rows] using h.shift.wk
    have grow : Δ ⊢[PRAAx] le (sh M) N := le_trans (le_add_right _ _) (le_succ_self _)
    have rowBound := row_at w (sh x) (sh b) (sh A) (sh r) (sh M+i) valid (le_trans ht grow)
    have common := bounded_radius_mono_den (positive_product _ _ (le_trans (unit_positive _) ht) (unit_positive _))
      (mul_le_mul_right (unit (sh r)) grow) rowBound
    exact bound_congr (offset_at w (sh M) i (sh x)).eqSymm (.eqRefl _) (.eqRefl _) common
  have total := sum_bound (offB w) L (pairT M x) A (M*unit r) hB values
  exact bounded_radius_mono _ _ _ _ _ hB (unit_positive _)
    (le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (A*unit r) hL)) total

private def clipped (M b t : PTm n) : PTm n := monus M (monus M (cutoff b t))
ipra_subst clipped [subst_cutoff,PTm.subst_monus]

private theorem clipped_end (M b t : PTm n) (h : Γ ⊢[PRAAx] le M (cutoff b t)) :
    Γ ⊢[PRAAx] clipped M b t ≐ M := (congrMonus (.eqRefl _) h).eqTrans (monus_zero M)

private theorem clipped_at (M b t : PTm n) (h : Γ ⊢[PRAAx] le (cutoff b t) M) :
    Γ ⊢[PRAAx] clipped M b t ≐ cutoff b t := Common.monus_monus_of_le h

private theorem clipped_upper (M b t : PTm n) : Γ ⊢[PRAAx] le (clipped M b t) (cutoff b t) := by
  refine (le_total M (cutoff b t)).orE ?_ ?_
  · exact le_congr (clipped_end M b t Prf.hyp0).eqSymm (.eqRefl _) Prf.hyp0
  · exact le_congr (clipped_at M b t Prf.hyp0).eqSymm (.eqRefl _) (le_refl _)

private theorem next_cutoff (b t : PTm n) :
    Γ ⊢[PRAAx] cutoff b (succ t) ≐ unit b * cutoff b t :=
  (congrAp2 powF (succ_mul t b) (.eqRefl _)).eqTrans ((pw_add two (t*b) b).eqTrans (mul_comm _ _))

private def path (w : PTm 2) : PTm 2 :=
  let y : PTm 2 := var 1
  sum w (clipped (fstT y) (fstT (sndT y)) (var 0)) (sndT (sndT y))

private theorem path_at (w : PTm 2) (M b t x : PTm n) :
    Γ ⊢[PRAAx] inst2 (path w) t (pairT M (pairT b x)) ≐ sum w (clipped M b t) x := by
  simp only [inst2,path,GaussianRationalFiniteSum.subst_sum,subst_clipped,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]
  have sub := snd_pair (Γ := Γ) M (pairT b x)
  have ci : Γ ⊢[PRAAx] clipped (fstT (pairT M (pairT b x))) (fstT (sndT (pairT M (pairT b x)))) t ≐ clipped M b t := by
    ipra_congr (clipped (var 0) (var 1) (var 2) : PTm 3) with
      [fst_pair M (pairT b x),(congrFst sub).eqTrans (fst_pair b x),.eqRefl t]
  exact sum_index_congr w ci ((congrSnd sub).eqTrans (snd_pair b x))

private theorem path_step (w : PTm 2) (x b A M t : PTm n) (h : Γ ⊢[PRAAx] rows w x b A) :
    Γ ⊢[PRAAx] distanceBounded (sum w (clipped M b (succ t)) x) (sum w (clipped M b t) x)
      (A*unit b) (unit t) := by
  let S := cutoff b t
  let T := clipped M b (succ t)
  have step : Γ ⊢[PRAAx] le S (cutoff b (succ t)) := pw_le_pw_exp (Common.one_le_succ one) (mul_le_mul_right b (le_succ_self t))
  refine (le_total M S).orE ?_ ?_
  · let Δ := le M S :: Γ
    have before := sum_index_congr w (clipped_end M b t (Prf.hyp0 : Δ ⊢[PRAAx] _)) (.eqRefl x)
    have after := sum_index_congr w (clipped_end M b (succ t) (le_trans Prf.hyp0 step.wk)) (.eqRefl x)
    exact distance_congr after.eqSymm before.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive _) (zero_le _) (distance_refl_zero _ _ (unit_positive _)))
  · let Δ := le S M :: Γ
    have hm : Δ ⊢[PRAAx] le S M := Prf.hyp0
    have hs : Δ ⊢[PRAAx] le S T := by
      refine (le_total M (cutoff b (succ t))).orE ?_ ?_
      · exact le_congr (.eqRefl _) (clipped_end M b (succ t) Prf.hyp0).eqSymm hm.wk
      · exact le_congr (.eqRefl _) (clipped_at M b (succ t) Prf.hyp0).eqSymm step.wk.wk
    let L := monus T S
    have last : Δ ⊢[PRAAx] T ≐ S+L := eq_add_of_le hs
    have hL : Δ ⊢[PRAAx] le L (unit b*S) := le_trans (Common.monus_le_self T S)
      (le_congr (.eqRefl _) (next_cutoff b t) (clipped_upper M b (succ t)))
    have rng := window w x b A S L t (unit b) h.wk (le_refl _) hL
    have add := (sum_index_congr w last (.eqRefl x)).eqTrans (GaussianRationalMatrixFiniteSums.sum_split w S L x)
    have equal := (qsub_congr add (sum_index_congr w (clipped_at M b t hm) (.eqRefl x))).eqTrans
      (qadd_sub_cancel (sum w S x) (sum (offB w) L (pairT S x)) (sum_canonical _ _ _))
    exact bound_congr equal.eqSymm (.eqRefl _) (.eqRefl _) rng

/-- The two actual prefixes, at the dyadic cutoff and any later
endpoint, are within 2*A*2^b / 2^t. -/
theorem finite_tail (w : PTm 2) (x b A M t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] rows w x b A) (hm : Γ ⊢[PRAAx] le (cutoff b t) M) :
    Γ ⊢[PRAAx] distanceBounded (sum w M x) (sum w (cutoff b t) x) (two*(A*unit b)) (unit t) := by
  let y := pairT M (pairT b x)
  let C := A*unit b
  have adj : Γ ⊢[PRAAx] geometricPathRows (path w) y t M C := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh M) :: Γ.map Fm.shift
    let k := sh t+j
    have valid : Δ ⊢[PRAAx] rows w (sh x) (sh b) (sh A) := by
      simpa only [sh,Fm.shift,Syn.shift,subst_rows] using h.shift.wk
    have nextStep := path_step w (sh x) (sh b) (sh A) (sh M) k valid
    have advance := congrInst2 (Γ := Δ) (path w) (add_succ (sh t) j) (.eqRefl (pairT (sh M) (pairT (sh b) (sh x))))
    have prev := path_at (Γ := Δ) w (sh M) (sh b) k (sh x)
    have next := advance.eqTrans (path_at w (sh M) (sh b) (succ k) (sh x))
    simpa only [Δ,k,j,sh,Syn.shift,y,C,subst_pairT,subst_unit,PTm.subst_mul]
      using distance_congr next.eqSymm prev.eqSymm (.eqRefl _) (.eqRefl _) nextStep
  have dist := geometric_path_bound (path w) y t M C adj
  have hmend : Γ ⊢[PRAAx] le M (cutoff b (t+M)) := by
    have l := le_trans (le_add_left M t) (le_congr (Common.mul_one_right (t+M)) (.eqRefl _) (mul_le_mul_left (t+M) hb))
    exact le_trans (le_trans (le_succ_self M) (RationalClosure.succ_le_two_pow M))
      (pw_le_pw_exp (Common.one_le_succ one) l)
  have left := (path_at w M b (t+M) x).eqTrans (sum_index_congr w (clipped_end M b (t+M) hmend) (.eqRefl x))
  have right := (path_at w M b t x).eqTrans (sum_index_congr w (clipped_at M b t hm) (.eqRefl x))
  have sharp := distance_congr left right (.eqRefl _) (.eqRefl _) dist
  have before : Γ ⊢[PRAAx] le (pred (unit M)) (unit M) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive M)).eqSymm (le_succ_self _)
  apply distance_radius_mono _ _ _ _ (two*C) (unit t) (unit_positive (t+M)) (unit_positive t) _ sharp
  have pay := mul_le_mul_left (two*C*unit t) before
  exact le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] two*C*unit t*unit M ≐ (two*C)*(unit t*unit M)).eqTrans
    (congrMul (.eqRefl _) (pw_add two t M).eqSymm)) pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianDyadicRowTail
