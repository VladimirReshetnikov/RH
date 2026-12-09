import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistCoefficient

/-!
# The tail of the residue sum right of one

The residue sum `Σ_{i<X} w(i+1)·residueValue q d (i+1)` (body `residueBody weightBody` at
`parameters q d c (weightData l K p a b u v den)`) has the same decay as the class sum of
`MellinBridgeTail`: the coefficient `residueValue q d t = (count q+1)·[t ≡ 1 (q)]·(1 − (t|d))` is
at most `2·(count q + 1)` in absolute value. This module repeats the dyadic row argument of
`MellinBridgeTail` with a coefficient bounded by an arbitrary constant.

* `entry_at_level`: for a coefficient `Y` with `|Y| ≤ Cb`, at a dyadic level `r' ≥ r` with
  `t ≥ 2^{2b·r'}` and `binaryLength t ≤ 2b(r'+1)`: `|w(t)·Y| ≤ (2b·65·Cb)/(t·2^r)`.
* `residue_rows`: the residue body satisfies `rows … (2b) (residueCap q b)`,
  `residueCap q b = 2b·65·2(count q + 1)`.
* `residue_tail`: two residue sums with cutoffs `M, N ≥ 2^{2b·t}` differ by at most
  `4·residueCap q b·2b/2^t`.

The estimates use only `b < a`, `p ≥ 7` and `den ≥ 1`; nothing about `d`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianDyadicRowTail (rows cutoff subst_cutoff)
open GaussianDyadicPrefixBounds (after_cutoff_linear)
open GeneratedExponentTables (count subst_count)
open MellinTwistCoefficient (residueValue residueBody residue_at residue_value_bound)
open PrimeRemainderComplexFiniteEuler (weightBody weightData weight_at entryWeight subst_weightData)
open PrimeRemainderDirectTwistedFubini (parameters subst_parameters)
open RawCharacterFractionalLogWeight (stride subst_stride)
open RawCharacterRightStripTail (weighted_phase_of_weight fraction_weight)
open RetainedPrimePowerConvolution (log_weight_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The row constant of the residue sum: `2b·65·2(count q + 1)`. -/
def residueCap (q b : PTm n) : PTm n := (stride one b*num 65)*(succ (count q)*two)

ipra_subst residueCap [subst_stride,subst_count,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem bit_length_bound (N S : PTm n) (hN : Γ ⊢[PRAAx] le one N)
    (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (cutoff S (quo (pred (binaryLength N)) S)) N ⋏
      le (binaryLength N) (S*succ (quo (pred (binaryLength N)) S)) := by
  let B := binaryLength N
  have hPos := Common.pos_of_one_le hS
  have lower := unit_monotone (Division.quo_mul_le (x := pred B) hPos)
  have upper := Division.lt_mul_succ_quo (x := pred B) hPos
  refine .orE (zero_or_succ B) ?_ ?_
  · let Δ := (B ≐ zero) :: Γ
    have read : Δ ⊢[PRAAx] pred B ≐ zero := by
      have e : Δ ⊢[PRAAx] pred B ≐ pred (zero : PTm n) := by
        ipra_congr (pred (var 0) : PTm 1) with [Prf.hyp0]
      exact e.eqTrans pred_zero
    have U : Δ ⊢[PRAAx] unit (pred B) ≐ one :=
      (congrAp2 powF read (.eqRefl _)).eqTrans (pw_zero two)
    exact .andI (le_trans lower.wk (le_congr U.eqSymm (.eqRefl _) hN.wk))
      (le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _))
  · let Δ := (B ≐ succ (pred B)) :: Γ
    have exactB : Δ ⊢[PRAAx] B ≐ succ (pred B) := Prf.hyp0
    have prev : Δ ⊢[PRAAx] lt (pred B) B := le_congr (.eqRefl _) exactB.eqSymm (le_refl _)
    have hPrev : Δ ⊢[PRAAx] le (unit (pred B)) N :=
      .orE (le_total (unit (pred B)) N) Prf.hyp0
        (.botE _ (.impE (binary_length_minimal N (pred B) prev.wk) Prf.hyp0))
    exact .andI (le_trans lower.wk hPrev)
      (le_congr exactB.eqSymm (.eqRefl _) upper.wk)

/-- One term `w(N)·Y` with `|Y| ≤ Cb` at a dyadic level `r' ≥ r`. -/
theorem entry_at_level (Y Cb l K p a b u v den N r r' : PTm n)
    (hY : Γ ⊢[PRAAx] bounded Y Cb one)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) (order : Γ ⊢[PRAAx] le r r')
    (height : Γ ⊢[PRAAx] le (cutoff (stride one b) r') N)
    (width : Γ ⊢[PRAAx] le (binaryLength N) (stride one b*succ r')) :
    Γ ⊢[PRAAx] bounded (qmul (entryWeight l K p a b u v den N) Y) ((stride one b*num 65)*Cb) (N*unit r) := by
  have hN : Γ ⊢[PRAAx] le one N := le_trans (unit_positive _) height
  have hJN : Γ ⊢[PRAAx] le (pw two ((r'+r')*b)) N :=
    le_congr (congrAp2 powF (show Γ ⊢[PRAAx] r'*stride one b ≐ (r'+r')*b by unfold stride; ipra_ring) (.eqRefl _))
      (.eqRefl _) height
  have hP : Γ ⊢[PRAAx] le one (N*unit (r'+r')) := positive_product _ _ hN (unit_positive _)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := Common.one_le_succ (num 63)
  have hD : Γ ⊢[PRAAx] le one ((N*unit (r'+r'))*num 64) := positive_product _ _ hP h64
  have fw := fraction_weight (r'+r') K a b N hb ha hJN
  have wp := weighted_phase_of_weight (N*unit (r'+r')) K p N a b u v den hp hN hP fw hd
  have lw := log_weight_bound l N (binaryLength N) (binary_length_correct (Γ := Γ) N).andE₁
  have prod := bounded_product _ _ _ _ _ _ hD (le_refl one) (bounded_product_one_left hD lw wp) hY
  have w1 : Γ ⊢[PRAAx] le (binaryLength N) (stride one b*unit r') :=
    le_trans width (mul_le_mul_left _ (RationalClosure.succ_le_two_pow r'))
  have w2 : Γ ⊢[PRAAx] le (unit r) (unit r') := unit_monotone order
  have step : Γ ⊢[PRAAx] le (((binaryLength N*num 65)*Cb)*(N*unit r))
      (((stride one b*unit r')*num 65*Cb)*(N*unit r')) :=
    AnalyticNumberTheory.PhiLower.le_mul_mono
      (mul_le_mul_right _ (mul_le_mul_right (num 65) w1)) (mul_le_mul_left N w2)
  have pad : Γ ⊢[PRAAx] le (((stride one b*unit r')*num 65*Cb)*(N*unit r'))
      (num 64*(((stride one b*unit r')*num 65*Cb)*(N*unit r'))) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ h64)
  have split : Γ ⊢[PRAAx] num 64*(((stride one b*unit r')*num 65*Cb)*(N*unit r')) ≐
      ((stride one b*num 65)*Cb)*(((N*unit (r'+r'))*num 64)*one) := by
    have e : Γ ⊢[PRAAx] unit (r'+r') ≐ unit r'*unit r' := pw_add two r' r'
    refine (show Γ ⊢[PRAAx] num 64*(((stride one b*unit r')*num 65*Cb)*(N*unit r')) ≐
        ((stride one b*num 65)*Cb)*(((N*(unit r'*unit r'))*num 64)*one) by ipra_ring).eqTrans ?_
    exact congrMul (.eqRefl _) (congrMul (congrMul (congrMul (.eqRefl N) e.eqSymm) (.eqRefl _)) (.eqRefl _))
  have rad : Γ ⊢[PRAAx] le (((binaryLength N*num 65)*Cb)*(N*unit r))
      (((stride one b*num 65)*Cb)*(((N*unit (r'+r'))*num 64)*one)) :=
    le_trans step (le_congr (.eqRefl _) split pad)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD (le_refl one))
    (positive_product _ _ hN (unit_positive r)) rad prod

/-- One term of the residue sum, at any dyadic level. -/
theorem row_point (q d c l K p a b u v den i r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) (hN : Γ ⊢[PRAAx] le (cutoff (stride one b) r) (succ i)) :
    Γ ⊢[PRAAx] bounded (inst2 (residueBody weightBody) i (parameters q d c (weightData l K p a b u v den)))
      (residueCap q b) (succ i*unit r) := by
  have read : Γ ⊢[PRAAx] inst2 (residueBody weightBody) i (parameters q d c (weightData l K p a b u v den)) ≐
      qmul (entryWeight l K p a b u v den (succ i)) (residueValue q d (succ i)) :=
    (residue_at weightBody q d c (weightData l K p a b u v den) i).eqTrans
      (qmul_congr (weight_at l K p a b u v den i) (.eqRefl _))
  refine bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) ?_
  have hY := residue_value_bound (Γ := Γ) q d (succ i)
  have hS : Γ ⊢[PRAAx] le one (stride one b) := positive_product _ _ Common.one_le_two hb
  have cover := bit_length_bound (succ i) (stride one b) (Common.one_le_succ i) hS
  refine .orE (le_total (quo (pred (binaryLength (succ i))) (stride one b)) r) ?_ ?_
  · exact entry_at_level _ _ l K p a b u v den (succ i) r r hY.wk hb.wk ha.wk hp.wk hd.wk (le_refl _) hN.wk
      (le_trans cover.andE₂.wk (mul_le_mul_left _ (Order.succ_le_succ Prf.hyp0)))
  · exact entry_at_level _ _ l K p a b u v den (succ i) r _ hY.wk hb.wk ha.wk hp.wk hd.wk Prf.hyp0
      cover.andE₁.wk cover.andE₂.wk

/-- **Dyadic rows.** The residue body decays at rate `2b` with constant `residueCap q b`. -/
theorem residue_rows (q d c l K p a b u v den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] rows (residueBody weightBody) (parameters q d c (weightData l K p a b u v den))
      (stride one b) (residueCap q b) := by
  refine .allI (.allI (.impI ?_))
  let sh (z : PTm n) : PTm (n+2) := Syn.shift (Syn.shift z)
  let r : PTm (n+2) := var (Fin.succ (0 : Fin (n+1)))
  let i : PTm (n+2) := var 0
  let Δ := le (cutoff (stride one (sh b)) r) (succ i) :: (Γ.map Fm.shift).map Fm.shift
  have hb' : Δ ⊢[PRAAx] le one (sh b) := (Order.shift_one_le (Order.shift_one_le hb)).wk
  have ha' : Δ ⊢[PRAAx] lt (sh b) (sh a) := (Order.shift_lt (Order.shift_lt ha)).wk
  have hd' : Δ ⊢[PRAAx] le one (sh den) := (Order.shift_one_le (Order.shift_one_le hd)).wk
  have hp' : Δ ⊢[PRAAx] le (num 7) (sh p) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_le,PTm.subst_num] using hp.shift.shift.wk
  have point := row_point (sh q) (sh d) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i r
    hb' ha' hp' hd' (Prf.hyp0 : Δ ⊢[PRAAx] _)
  simpa only [i,r,Δ,sh,Syn.shift,subst_parameters,subst_weightData,subst_residueCap,subst_stride,subst_cutoff,
    GaussianCoefficientNameBounds.subst_unit,subst_count,Syn.subst_var,one,PTm.subst_zero,PTm.subst_succ,
    PTm.subst_mul,PTm.subst_num] using point

/-- **Tail.** Two residue sums with cutoffs beyond `2^{2b·t}` differ by at most
`4·residueCap q b·2b/2^t`. -/
theorem residue_tail (q d c l K p a b u v den M N t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (cutoff (stride one b) t) M) (hN : Γ ⊢[PRAAx] le (cutoff (stride one b) t) N) :
    Γ ⊢[PRAAx] distanceBounded (sum (residueBody weightBody) M (parameters q d c (weightData l K p a b u v den)))
      (sum (residueBody weightBody) N (parameters q d c (weightData l K p a b u v den)))
      (num 4*(residueCap q b*stride one b)) (unit t) :=
  after_cutoff_linear _ _ _ _ M N t (positive_product _ _ Common.one_le_two hb)
    (residue_rows q d c l K p a b u v den hb ha hp hd) hM hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistTail
