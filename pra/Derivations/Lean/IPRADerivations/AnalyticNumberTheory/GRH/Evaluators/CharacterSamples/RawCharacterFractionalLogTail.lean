import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterFractionalLogWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerEulerLine
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalMatrixFiniteSums

/-! Uniform tails of the actual varying-real-part logarithmic coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_den)
open GaussianRationalFiniteSum (sum sum_canonical sum_index_congr subst_sum)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same
  distance_symmetric distance_triangle_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open GaussianRationalHorner (positive_product)
open ComplexQuarticDyadicTail (geometricPathRows geometric_path_bound)
open RawCharacterDyadicRate (gap subst_gap)
open RawCharacterFractionalLogWeight (body data subst_data stride subst_stride block_bound_at_gap)
open RetainedPrimePowerEulerLine (source subst_source)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The starting cutoff after r strides of logarithmic order k. -/
def stage (r k b : PTm n) : PTm n := unit (r*stride k b)

ipra_subst stage [subst_unit,subst_stride,PTm.subst_mul]

private theorem stage_succ (r k b : PTm n) :
    Γ ⊢[PRAAx] stage (succ r) k b ≐ stage r k b*unit (stride k b) :=
  (congrAp2 powF (succ_mul r (stride k b)) (.eqRefl _)).eqTrans
    (pw_add two (r*stride k b) (stride k b))

private theorem stage_mono {r s : PTm n} (k b : PTm n) (h : Γ ⊢[PRAAx] le r s) :
    Γ ⊢[PRAAx] le (stage r k b) (stage s k b) :=
  GaussianExponentialReference.unit_monotone (mul_le_mul_right (stride k b) h)

private def clipped (M r k b : PTm n) : PTm n := monus M (monus M (stage r k b))

ipra_subst clipped [subst_stage,PTm.subst_monus]

private theorem clipped_done (M r k b : PTm n) (h : Γ ⊢[PRAAx] le M (stage r k b)) :
    Γ ⊢[PRAAx] clipped M r k b ≐ M :=
  (congrMonus (.eqRefl _) h).eqTrans (monus_zero _)

private theorem clipped_active (M r k b : PTm n) (h : Γ ⊢[PRAAx] le (stage r k b) M) :
    Γ ⊢[PRAAx] clipped M r k b ≐ stage r k b := Common.monus_monus_of_le h

private theorem clipped_upper (M r k b : PTm n) : Γ ⊢[PRAAx] le (clipped M r k b) (stage r k b) :=
  .orE (le_total M (stage r k b))
    (le_congr (clipped_done M r k b Prf.hyp0).eqSymm (.eqRefl _) Prf.hyp0)
    (le_congr (clipped_active M r k b Prf.hyp0).eqSymm (.eqRefl _) (le_refl _))

/-- The row magnitude accumulated over one stride. -/
def strideBudget (k b : PTm n) : PTm n := (pw (stride k b) k*num 17)*unit (stride k b)

ipra_subst strideBudget [subst_stride,subst_unit,subst_ap2,PTm.subst_mul,PTm.subst_num]

private theorem denom_gap (a b : PTm n) (ha : Γ ⊢[PRAAx] lt b a) :
    Γ ⊢[PRAAx] gap b a b :=
  .andI (le_trans (le_succ_self b) ha)
    (le_congr (mul_comm b (succ b)) (.eqRefl _) (mul_le_mul_left b ha))

private theorem clipped_step (M r q ordinal c K p l a b g u v den k : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p den)
    (hb : Γ ⊢[PRAAx] le one b) (hgap : Γ ⊢[PRAAx] gap g a b) :
    let x := data q ordinal c K p l a b u v den k
    Γ ⊢[PRAAx] distanceBounded (sum body (clipped M (succ r) k g) x)
      (sum body (clipped M r k g) x) (strideBudget k g) (unit r) := by
  let x := data q ordinal c K p l a b u v den k
  let A := stage r k g
  let B := clipped M (succ r) k g
  let L := monus B A
  have advance := stage_mono (Γ := Γ) k g (le_succ_self r)
  have hu := unit_positive (Γ := Γ) r
  refine .orE (le_total M A) ?_ ?_
  · let Δ := le M A :: Γ
    have done : Δ ⊢[PRAAx] le M A := Prf.hyp0
    have first := sum_index_congr body (clipped_done M r k g done) (.eqRefl x)
    have last := sum_index_congr body (clipped_done M (succ r) k g (le_trans done advance.wk)) (.eqRefl x)
    exact distance_congr last.eqSymm first.eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hu.wk (zero_le _) (distance_refl_zero (sum body M x) (unit r) hu.wk))
  · let Δ := le A M :: Γ
    have live : Δ ⊢[PRAAx] le A M := Prf.hyp0
    have lower : Δ ⊢[PRAAx] le A B := by
      refine .orE (le_total M (stage (succ r) k g)) ?_ ?_
      · exact le_congr (.eqRefl _) (clipped_done M (succ r) k g Prf.hyp0).eqSymm live.wk
      · exact le_congr (.eqRefl _) (clipped_active M (succ r) k g Prf.hyp0).eqSymm advance.wk.wk
    have cut := eq_add_of_le lower
    have cap := le_congr cut (.eqRefl _) (clipped_upper (Γ := Δ) M (succ r) k g)
    have room := le_trans (le_add_left L A) (le_congr (.eqRefl _) (stage_succ r k g) cap)
    have split := (sum_index_congr body cut (.eqRefl x)).eqTrans
      (GaussianRationalMatrixFiniteSums.sum_split body A L x)
    have first := sum_index_congr body (clipped_active M r k g live) (.eqRefl x)
    have read := (qsub_congr split first).eqTrans
      (qadd_sub_cancel _ _ (sum_canonical (offB body) L (pairT A x)))
    have hs' := hs.wk (ψ := le A M)
    have actual := block_bound_at_gap q ordinal c K p l a b g u v den A L (succ r*stride k g) k r
      (unit (stride k g)) hs'.andE₁ hs'.andE₂.andE₁ hs'.andE₂.andE₂.andE₁ hs'.andE₂.andE₂.andE₂.andE₁
      hb.wk hgap.wk hs'.andE₂.andE₂.andE₂.andE₂ (le_refl _) room cap
      (le_congr (mul_comm (succ r) (stride k g)).eqSymm (.eqRefl _) (le_refl _))
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono_den hu.wk
        (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (unit r) (Common.one_le_succ (num 15)))) actual)

private def pathBody : PTm 2 :=
  let x := var 1
  let m := fstT (fstT x)
  let k := fstT (sndT (fstT x))
  let b := sndT (sndT (fstT x))
  sum body (clipped m (var 0) k b) (sndT x)

private def pathData (M k b x : PTm n) : PTm n := pairT (pairT M (pairT k b)) x

ipra_subst pathData [subst_pairT]

private theorem path_at (M r k b x : PTm n) :
    Γ ⊢[PRAAx] inst2 pathBody r (pathData M k b x) ≐ sum body (clipped M r k b) x := by
  let y := pairT M (pairT k b)
  have first := fst_pair (Γ := Γ) y x
  have pair := (congrSnd first).eqTrans (snd_pair M (pairT k b))
  simp only [pathBody,pathData,inst2,subst_sum,subst_clipped,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  apply sum_index_congr body _ (snd_pair y x)
  ipra_congr (clipped (var 0) (var 1) (var 2) (var 3) : PTm 4) with [
    (congrFst first).eqTrans (fst_pair M (pairT k b)),.eqRefl r,
    (congrFst pair).eqTrans (fst_pair k b),(congrSnd pair).eqTrans (snd_pair k b)]

/-- For every finite cutoff beyond stage r, the actual order-k
logarithmic tail is bounded by twice the stride budget divided by 2^r. -/
theorem finite_tail_at_gap (M r q ordinal c K p l a b g u v den k : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p den)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hStart : Γ ⊢[PRAAx] le (stage r k g) M) :
    let x := data q ordinal c K p l a b u v den k
    Γ ⊢[PRAAx] distanceBounded (sum body M x) (sum body (stage r k g) x)
      (two*strideBudget k g) (unit r) := by
  let x := data q ordinal c K p l a b u v den k
  let L := GaussianRootSchedule.binaryLength M
  let C := strideBudget k g
  have stridePos := positive_product (succ k) g (Common.one_le_succ k) hg
  have hEnd : Γ ⊢[PRAAx] le M (stage (r+L) k g) :=
    le_trans (GaussianRootSchedule.binary_length_correct M).andE₁
      (GaussianExponentialReference.unit_monotone
        (le_trans (le_add_left L r) (le_congr (Common.mul_one_right _)
          (.eqRefl _) (mul_le_mul_left (r+L) stridePos))))
  have rows : Γ ⊢[PRAAx] geometricPathRows pathBody (pathData M k g x) r L C := by
    refine .allI (.impI ?_)
    simp only [x,C,Syn.shift,subst_pathData,subst_data,subst_strideBudget]
    let sh (X : PTm n) := Syn.shift X
    let Δ := Γ.map Fm.shift
    let i : PTm (n+1) := var 0
    let y := data (sh q) (sh ordinal) (sh c) (sh K) (sh p) (sh l) (sh a) (sh b)
      (sh u) (sh v) (sh den) (sh k)
    have src : Δ ⊢[PRAAx] source (sh q) (sh ordinal) (sh c) (sh p) (sh den) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_source] using hs.shift
    let Δ' := lt i (sh L) :: Δ
    have gap' : Δ' ⊢[PRAAx] gap (sh g) (sh a) (sh b) := by
      simpa only [Δ,Δ',sh,Fm.shift,Syn.shift,subst_gap] using hgap.shift.wk
    have step := clipped_step (sh M) (sh r+i) (sh q) (sh ordinal) (sh c) (sh K) (sh p)
      (sh l) (sh a) (sh b) (sh g) (sh u) (sh v) (sh den) (sh k)
      (show Δ' ⊢[PRAAx] _ from src.wk) (Order.shift_one_le hb).wk gap'
    have nextIndex : Δ' ⊢[PRAAx] clipped (sh M) (sh r+succ i) (sh k) (sh g) ≐
        clipped (sh M) (succ (sh r+i)) (sh k) (sh g) := by
      ipra_congr (clipped (var 0) (var 1) (var 2) (var 3) : PTm 4)
        with [.eqRefl _,add_succ (sh r) i,.eqRefl _,.eqRefl _]
    have next := (path_at (sh M) (sh r+succ i) (sh k) (sh g) y).eqTrans
      (sum_index_congr body nextIndex (.eqRefl y))
    exact distance_congr next.eqSymm (path_at (sh M) (sh r+i) (sh k) (sh g) y).eqSymm
      (.eqRefl _) (.eqRefl _) step
  have total := geometric_path_bound pathBody (pathData M k g x) r L C rows
  have first := (path_at M r k g x).eqTrans (sum_index_congr body (clipped_active M r k g hStart) (.eqRefl x))
  have last := (path_at M (r+L) k g x).eqTrans
    (sum_index_congr body (clipped_done M (r+L) k g hEnd) (.eqRefl x))
  have full := distance_congr last first (.eqRefl _) (.eqRefl _) total
  have predLe : Γ ⊢[PRAAx] le (pred (unit L)) (unit L) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le (unit_positive L)).eqSymm (le_succ_self _)
  have pay : Γ ⊢[PRAAx] le (two*C*pred (unit L)*unit r) (two*C*unit (r+L)) :=
    le_congr (by ipra_ring)
      ((by ipra_ring : Γ ⊢[PRAAx] two*C*unit r*unit L ≐ two*C*(unit r*unit L)).eqTrans
        (congrMul (.eqRefl _) (pw_add two r L).eqSymm))
      (mul_le_mul_left (two*C*unit r) predLe)
  exact distance_radius_mono _ _ _ _ _ _ (unit_positive (r+L)) (unit_positive r) pay full

/-- For every finite cutoff beyond stage r, the actual order-k
logarithmic tail is bounded by twice the stride budget divided by 2^r. -/
theorem finite_tail (M r q ordinal c K p l a b u v den k : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p den)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hStart : Γ ⊢[PRAAx] le (stage r k b) M) :
    let x := data q ordinal c K p l a b u v den k
    Γ ⊢[PRAAx] distanceBounded (sum body M x) (sum body (stage r k b) x)
      (two*strideBudget k b) (unit r) :=
  finite_tail_at_gap M r q ordinal c K p l a b b u v den k hs hb hb (denom_gap a b ha) hStart

/-- Cauchy's finite comparison for two arbitrary future cutoffs on
the same observation clocks. -/
theorem two_cutoff_at_gap (M N r q ordinal c K p l a b g u v den k : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p den)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hgap : Γ ⊢[PRAAx] gap g a b)
    (hM : Γ ⊢[PRAAx] le (stage r k g) M)
    (hN : Γ ⊢[PRAAx] le (stage r k g) N) :
    let x := data q ordinal c K p l a b u v den k
    Γ ⊢[PRAAx] distanceBounded (sum body M x) (sum body N x)
      (num 4*strideBudget k g) (unit r) := by
  have hU := unit_positive (Γ := Γ) r
  have h1 := finite_tail_at_gap M r q ordinal c K p l a b g u v den k hs hb hg hgap hM
  have h2 := finite_tail_at_gap N r q ordinal c K p l a b g u v den k hs hb hg hgap hN
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU h1 (distance_symmetric _ _ _ _ hU h2))

/-- Cauchy's finite comparison for two arbitrary future cutoffs on
the same observation clocks. -/
theorem two_cutoff (M N r q ordinal c K p l a b u v den k : PTm n)
    (hs : Γ ⊢[PRAAx] source q ordinal c p den)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (hM : Γ ⊢[PRAAx] le (stage r k b) M)
    (hN : Γ ⊢[PRAAx] le (stage r k b) N) :
    let x := data q ordinal c K p l a b u v den k
    Γ ⊢[PRAAx] distanceBounded (sum body M x) (sum body N x)
      (num 4*strideBudget k b) (unit r) :=
  two_cutoff_at_gap M N r q ordinal c K p l a b b u v den k hs hb hb (denom_gap a b ha) hM hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterFractionalLogTail
