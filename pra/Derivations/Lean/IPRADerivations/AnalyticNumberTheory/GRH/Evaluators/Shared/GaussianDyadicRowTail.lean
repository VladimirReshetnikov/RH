import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Quartic.ComplexQuarticDyadicTail
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums
import IPRADerivations.Analysis.Series.Telescoping.GaussianRationalParameterTelescope

/-! A finite Gaussian prefix with reciprocal decay on successive dyadic
scales. The bound also applies to rows weighted by a bounded multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianDyadicRowTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_den)
open GaussianRationalMetric (bounded subst_bounded distanceBounded qsub)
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

private theorem cutoff_one (i : PTm n) : Γ ⊢[PRAAx] cutoff one i ≐ unit i :=
  congrAp2 powF (Common.mul_one_right i) (.eqRefl _)

private theorem clipped_scale (M b i : PTm n) :
    Γ ⊢[PRAAx] clipped M one (i*b) ≐ clipped M b i :=
  congrMonus (.eqRefl _) (congrMonus (.eqRefl _) (cutoff_one (i*b)))

private theorem one_doubling (w : PTm 2) (x b A M t i : PTm n)
    (h : Γ ⊢[PRAAx] rows w x b A) (hi : Γ ⊢[PRAAx] le (t*b) i) :
    Γ ⊢[PRAAx] distanceBounded (sum w (clipped M one (succ i)) x)
      (sum w (clipped M one i) x) A (unit t) := by
  let S := cutoff one i
  let T := clipped M one (succ i)
  have cur : Γ ⊢[PRAAx] le (cutoff b t) S :=
    le_congr (.eqRefl _) (cutoff_one i).eqSymm (pw_le_pw_exp (Common.one_le_succ one) hi)
  have next : Γ ⊢[PRAAx] cutoff one (succ i) ≐ S+S :=
    (cutoff_one (succ i)).eqTrans ((pw_succ two i).eqTrans
      ((by ipra_ring : Γ ⊢[PRAAx] unit i*two ≐ unit i+unit i).eqTrans
        (congrAdd (cutoff_one i).eqSymm (cutoff_one i).eqSymm)))
  have grow : Γ ⊢[PRAAx] le S (cutoff one (succ i)) :=
    le_congr (.eqRefl _) next.eqSymm (le_add_right S S)
  refine (le_total M S).orE ?_ ?_
  · let Δ := le M S :: Γ
    have before := sum_index_congr w (clipped_end M one i (Prf.hyp0 : Δ ⊢[PRAAx] _)) (.eqRefl x)
    have after := sum_index_congr w (clipped_end M one (succ i) (le_trans Prf.hyp0 grow.wk)) (.eqRefl x)
    exact distance_congr after.eqSymm before.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same (unit_positive _) (zero_le _) (distance_refl_zero _ _ (unit_positive _)))
  · let Δ := le S M :: Γ
    have hm : Δ ⊢[PRAAx] le S M := Prf.hyp0
    have hs : Δ ⊢[PRAAx] le S T := by
      refine (le_total M (cutoff one (succ i))).orE ?_ ?_
      · exact le_congr (.eqRefl _) (clipped_end M one (succ i) Prf.hyp0).eqSymm hm.wk
      · exact le_congr (.eqRefl _) (clipped_at M one (succ i) Prf.hyp0).eqSymm grow.wk.wk
    let L := monus T S
    have last : Δ ⊢[PRAAx] T ≐ S+L := eq_add_of_le hs
    have room : Δ ⊢[PRAAx] le L S :=
      Order.monus_le_of_le_add (le_congr (.eqRefl _) next.wk (clipped_upper M one (succ i)))
    have hL : Δ ⊢[PRAAx] le L (one*S) := le_congr (.eqRefl _) (one_mul _).eqSymm room
    have rng := window w x b A S L t one h.wk cur.wk hL
    have add := (sum_index_congr w last (.eqRefl x)).eqTrans (GaussianRationalMatrixFiniteSums.sum_split w S L x)
    have equal := (qsub_congr add (sum_index_congr w (clipped_at M one i hm) (.eqRefl x))).eqTrans
      (qadd_sub_cancel (sum w S x) (sum (offB w) L (pairT S x)) (sum_canonical _ _ _))
    exact bound_congr equal.eqSymm (Common.mul_one_right _) (.eqRefl _) rng

private def subpath (w : PTm 2) : PTm 2 :=
  let y : PTm 2 := var 1
  sum w (clipped (fstT y) one (fstT (sndT y)+var 0)) (sndT (sndT y))

private theorem subpath_at (w : PTm 2) (M K i x : PTm n) :
    Γ ⊢[PRAAx] inst2 (subpath w) i (pairT M (pairT K x)) ≐ sum w (clipped M one (K+i)) x := by
  simp only [inst2,subpath,GaussianRationalFiniteSum.subst_sum,subst_clipped,subst_fstT,subst_sndT,
    PTm.subst_add,one,ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  have sub := snd_pair (Γ := Γ) M (pairT K x)
  have ci : Γ ⊢[PRAAx] clipped (fstT (pairT M (pairT K x))) one (fstT (sndT (pairT M (pairT K x)))+i) ≐
      clipped M one (K+i) := by
    ipra_congr (clipped (var 0) one (var 1) : PTm 2) with
      [fst_pair _ _,congrAdd ((congrFst sub).eqTrans (fst_pair K x)) (.eqRefl i)]
  exact sum_index_congr w ci ((congrSnd sub).eqTrans (snd_pair K x))

private theorem path_step_linear (w : PTm 2) (x b A M t : PTm n) (h : Γ ⊢[PRAAx] rows w x b A) :
    Γ ⊢[PRAAx] distanceBounded (sum w (clipped M b (succ t)) x) (sum w (clipped M b t) x)
      (b*A) (unit t) := by
  let K := t*b
  let y := pairT M (pairT K x)
  let f := subpath w
  let g := GaussianRationalParameterTelescope.forward f
  have rows : Γ ⊢[PRAAx] termsBounded g b y A (unit t) := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let i : PTm (n+1) := var 0
    let Δ := lt i (sh b) :: Γ.map Fm.shift
    have hs : Δ ⊢[PRAAx] rows w (sh x) (sh b) (sh A) := by
      simpa only [sh,Fm.shift,Syn.shift,subst_rows] using h.shift.wk
    have shK : sh K = sh t*sh b := by simp only [sh,K,Syn.shift,PTm.subst_mul]
    have adj := one_doubling w (sh x) (sh b) (sh A) (sh M) (sh t) (sh K+i) hs
      (by rw [← shK]; exact le_add_right _ _)
    let z := pairT (sh M) (pairT (sh K) (sh x))
    have left := (subpath_at (Γ := Δ) w (sh M) (sh K) (succ i) (sh x)).eqTrans
      (sum_index_congr w
        (by ipra_congr (clipped (var 0) one (var 1) : PTm 2) with [.eqRefl _,add_succ (sh K) i])
        (.eqRefl _))
    have right := subpath_at (Γ := Δ) w (sh M) (sh K) i (sh x)
    have term : Δ ⊢[PRAAx] bounded (qsub (inst2 f (succ i) z) (inst2 f i z)) (sh A) (unit (sh t)) :=
      bound_congr (qsub_congr left.eqSymm right.eqSymm) (.eqRefl _) (.eqRefl _) adj
    simpa only [Δ,sh,i,z,f,g,y,Syn.shift,subst_pairT,subst_unit,GaussianRationalParameterTelescope.forward_at] using term
  have summation := sum_bound g b y A (unit t) (unit_positive t) rows
  have finish : Γ ⊢[PRAAx] clipped M one (K+b) ≐ clipped M one (succ t*b) := by
    ipra_congr (clipped (var 0) one (var 1) : PTm 2) with [.eqRefl _,(succ_mul t b).eqSymm]
  have start : Γ ⊢[PRAAx] clipped M one (K+zero) ≐ clipped M one K := by
    ipra_congr (clipped (var 0) one (var 1) : PTm 2) with [.eqRefl _,add_zero K]
  have left := (subpath_at (Γ := Γ) w M K b x).eqTrans
    (sum_index_congr w (finish.eqTrans (clipped_scale M b (succ t))) (.eqRefl x))
  have right := (subpath_at (Γ := Γ) w M K zero x).eqTrans
    (sum_index_congr w (start.eqTrans (clipped_scale M b t)) (.eqRefl x))
  exact bound_congr ((GaussianRationalParameterTelescope.forward_sum f b y).eqTrans (qsub_congr left right))
    (.eqRefl _) (.eqRefl _) summation

/-- Sum the ordinary doublings first so the rate cost is linear. -/
theorem finite_tail_linear (w : PTm 2) (x b C M t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hm : Γ ⊢[PRAAx] le (cutoff b t) M)
    (h : Γ ⊢[PRAAx] rows w x b C) :
    Γ ⊢[PRAAx] distanceBounded (sum w M x) (sum w (cutoff b t) x) (two*(C*b)) (unit t) := by
  let y := pairT M (pairT b x)
  let cost := C*b
  have adj : Γ ⊢[PRAAx] geometricPathRows (path w) y t M cost := by
    refine .allI (.impI ?_)
    let sh (z : PTm n) := Syn.shift z
    let j : PTm (n+1) := var 0
    let Δ := lt j (sh M) :: Γ.map Fm.shift
    let k := sh t+j
    have valid : Δ ⊢[PRAAx] rows w (sh x) (sh b) (sh C) := by
      simpa only [sh,Fm.shift,Syn.shift,subst_rows] using h.shift.wk
    have nextStep := path_step_linear w (sh x) (sh b) (sh C) (sh M) k valid
    have advance := congrInst2 (Γ := Δ) (path w) (add_succ (sh t) j) (.eqRefl (pairT (sh M) (pairT (sh b) (sh x))))
    have prev := path_at (Γ := Δ) w (sh M) (sh b) k (sh x)
    have next := advance.eqTrans (path_at w (sh M) (sh b) (succ k) (sh x))
    simpa only [Δ,k,j,sh,Syn.shift,y,cost,subst_pairT,subst_unit,PTm.subst_mul]
      using distance_congr next.eqSymm prev.eqSymm (mul_comm _ _) (.eqRefl _) nextStep
  have dist := geometric_path_bound (path w) y t M cost adj
  have hmend : Γ ⊢[PRAAx] le M (cutoff b (t+M)) := by
    have l := le_trans (le_add_left M t) (le_congr (Common.mul_one_right (t+M)) (.eqRefl _) (mul_le_mul_left (t+M) hb))
    exact le_trans (le_trans (le_succ_self M) (RationalClosure.succ_le_two_pow M))
      (pw_le_pw_exp (Common.one_le_succ one) l)
  have left := (path_at w M b (t+M) x).eqTrans (sum_index_congr w (clipped_end M b (t+M) hmend) (.eqRefl x))
  have right := (path_at w M b t x).eqTrans (sum_index_congr w (clipped_at M b t hm) (.eqRefl x))
  have sharp := distance_congr left right (.eqRefl _) (.eqRefl _) dist
  have before : Γ ⊢[PRAAx] le (pred (unit M)) (unit M) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive M)).eqSymm (le_succ_self _)
  apply distance_radius_mono _ _ _ _ (two*cost) (unit t) (unit_positive (t+M)) (unit_positive t) _ sharp
  have pay := mul_le_mul_left (two*cost*unit t) before
  exact le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] two*cost*unit t*unit M ≐ (two*cost)*(unit t*unit M)).eqTrans
    (congrMul (.eqRefl _) (pw_add two t M).eqSymm)) pay

/-- Earlier coarse form of the uniform dyadic tail bound. -/
theorem finite_tail (w : PTm 2) (x b A M t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] rows w x b A) (hm : Γ ⊢[PRAAx] le (cutoff b t) M) :
    Γ ⊢[PRAAx] distanceBounded (sum w M x) (sum w (cutoff b t) x) (two*(A*unit b)) (unit t) :=
  distance_radius_mono_same (unit_positive t)
    (mul_le_mul_left two (mul_le_mul_left A
      (le_trans (le_succ_self b) (RationalClosure.succ_le_two_pow b))))
    (finite_tail_linear w x b A M t hb hm h)


end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianDyadicRowTail
