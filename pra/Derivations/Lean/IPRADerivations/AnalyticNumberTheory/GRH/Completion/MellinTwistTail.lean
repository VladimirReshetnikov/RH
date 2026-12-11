import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterDyadicRate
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

The `_at_gap` lemmas use an independent rate `g` when `a/b ≥ 1 + 1/g`. In particular
`g = 1` works at every rational point to the right of two, however fine the mesh.

The estimates at `g = b` use only `b < a`, `p ≥ 7` and `den ≥ 1`; nothing about `d`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bounded_product bounded_product_one_left)
open GaussianRationalFiniteSum (sum)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open GaussianDyadicRowTail (rows cutoff subst_cutoff)
open GaussianDyadicPrefixBounds (after_cutoff_linear)
open GeneratedExponentTables (count subst_count)
open MellinTwistCoefficient (residueValue residueBody residue_at residue_value_bound)
open PrimeRemainderComplexFiniteEuler (weightBody weightData weight_at entryWeight subst_weightData)
open PrimeRemainderDirectTwistedFubini (parameters subst_parameters)
open RawCharacterFractionalLogWeight (stride subst_stride)
open RawCharacterRightStripTail (weighted_phase_of_weight)
open RawCharacterDyadicRate (gap subst_gap)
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
  ipra_rcases zero_or_succ B as h0 | hs with [hN, lower, upper]
  · have h1 : (B ≐ zero) :: Γ ⊢[PRAAx] unit (pred B) ≐ one := by
      unfold unit
      ipra_rw [h0, pred_zero, pw_zero two]
    exact .andI (le_trans lower (le_congr h1.eqSymm (.eqRefl _) hN)) (le_congr h0.eqSymm (.eqRefl _) (zero_le _))
  · exact .andI (le_trans lower (.orE (le_total (unit (pred B)) N) Prf.hyp0
        (.botE _ (.impE (binary_length_minimal N (pred B) (le_congr (.eqRefl _) hs.eqSymm (le_refl _)).wk) Prf.hyp0))))
      (le_congr hs.eqSymm (.eqRefl _) upper)

/-- One term `w(N)·Y` with `|Y| ≤ Cb` at a dyadic level `r' ≥ r`. -/
theorem entry_at_level_with_rate (Y Cb l K p a b g u v den N r r' : PTm n)
    (hY : Γ ⊢[PRAAx] bounded Y Cb one)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] gap g a b) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) (order : Γ ⊢[PRAAx] le r r')
    (height : Γ ⊢[PRAAx] le (cutoff (stride one g) r') N)
    (width : Γ ⊢[PRAAx] le (binaryLength N) (stride one g*succ r')) :
    Γ ⊢[PRAAx] bounded (qmul (entryWeight l K p a b u v den N) Y) ((stride one g*num 65)*Cb) (N*unit r) := by
  have hN : Γ ⊢[PRAAx] le one N := le_trans (unit_positive _) height
  have hJN : Γ ⊢[PRAAx] le (pw two ((r'+r')*g)) N :=
    le_congr (congrAp2 powF (show Γ ⊢[PRAAx] r'*stride one g ≐ (r'+r')*g by unfold stride; ipra_ring) (.eqRefl _))
      (.eqRefl _) height
  have hP : Γ ⊢[PRAAx] le one (N*unit (r'+r')) := by ipra_metric_pos
  have hD : Γ ⊢[PRAAx] le one ((N*unit (r'+r'))*num 64) := by ipra_metric_pos
  ipra_radius_mono (bounded_product _ _ _ _ _ _ hD (le_refl one)
    (bounded_product_one_left hD
      (log_weight_bound l N (binaryLength N) (binary_length_correct (Γ := Γ) N).andE₁)
      (weighted_phase_of_weight (N*unit (r'+r')) K p N a b u v den hp hN hP
        (RawCharacterDyadicRate.weight (r'+r') g K a b N hb ha hJN) hd))
    hY)
  have w1 := le_trans width (mul_le_mul_left _ (RationalClosure.succ_le_two_pow r'))
  have w2 := unit_monotone order
  dsimp only [unit] at w1 w2 ⊢
  ipra_rw [pw_add two r' r']
  ipra_le! with [mul_le_mul_left (num 65*Cb*N) (AnalyticNumberTheory.PhiLower.le_mul_mono w1 w2)]

/-- One term of the residue sum, at any dyadic level. -/
theorem row_point_at_gap (q d c l K p a b g u v den i r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (ha : Γ ⊢[PRAAx] gap g a b) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) (hN : Γ ⊢[PRAAx] le (cutoff (stride one g) r) (succ i)) :
    Γ ⊢[PRAAx] bounded (inst2 (residueBody weightBody) i (parameters q d c (weightData l K p a b u v den)))
      (residueCap q g) (succ i*unit r) := by
  have hY := residue_value_bound (Γ := Γ) q d (succ i)
  have hS : Γ ⊢[PRAAx] le one (stride one g) := by ipra_pos [hg] using [stride]
  have cover := bit_length_bound (succ i) (stride one g) (Common.one_le_succ i) hS
  have main : Γ ⊢[PRAAx] bounded (qmul (entryWeight l K p a b u v den (succ i)) (residueValue q d (succ i)))
      (residueCap q g) (succ i*unit r) := by
    ipra_rcases le_total (quo (pred (binaryLength (succ i))) (stride one g)) r as hle | hge
        with [hb, ha, hp, hd, hN, hY, cover]
    · exact entry_at_level_with_rate _ _ l K p a b g u v den (succ i) r r hY hb ha hp hd (le_refl _) hN
        (le_trans cover.andE₂ (mul_le_mul_left _ (Order.succ_le_succ hle)))
    · exact entry_at_level_with_rate _ _ l K p a b g u v den (succ i) r _ hY hb ha hp hd hge
        cover.andE₁ cover.andE₂
  ipra_bound_congr main with
    [(residue_at weightBody q d c (weightData l K p a b u v den) i).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (weight_at l K p a b u v den i) (.eqRefl _))]

/-- **Dyadic rows.** The residue body decays at rate `2g` with constant `residueCap q g`. -/
theorem residue_rows_at_gap (q d c l K p a b g u v den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (ha : Γ ⊢[PRAAx] gap g a b) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] rows (residueBody weightBody) (parameters q d c (weightData l K p a b u v den))
      (stride one g) (residueCap q g) := by
  unfold rows
  ipra_enter [h] with [hb, hg, ha, hp, hd] using
    [subst_gap, subst_parameters, subst_weightData, subst_residueCap, subst_stride, subst_cutoff,
      GaussianCoefficientNameBounds.subst_unit, subst_count, one, PTm.subst_zero, PTm.subst_succ,
      PTm.subst_mul, PTm.subst_num]
  exact row_point_at_gap _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb hg ha hp hd h

/-- **Tail.** Two residue sums with cutoffs beyond `2^{2g·t}` differ by at most
`4·residueCap q g·2g/2^t`. -/
theorem residue_tail_at_gap (q d c l K p a b g u v den M N t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (ha : Γ ⊢[PRAAx] gap g a b) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (cutoff (stride one g) t) M) (hN : Γ ⊢[PRAAx] le (cutoff (stride one g) t) N) :
    Γ ⊢[PRAAx] distanceBounded (sum (residueBody weightBody) M (parameters q d c (weightData l K p a b u v den)))
      (sum (residueBody weightBody) N (parameters q d c (weightData l K p a b u v den)))
      (num 4*(residueCap q g*stride one g)) (unit t) :=
  after_cutoff_linear _ _ _ _ M N t (by ipra_pos [hg] using [stride])
    (residue_rows_at_gap q d c l K p a b g u v den hb hg ha hp hd) hM hN

/-- With `g ≤ b`, only the first cutoff needs improvement. We can retain the
original second cutoff and the old error budget throughout the remaining estimates. -/
theorem residue_tail_short (q d c l K p a b g u v den M N t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hg : Γ ⊢[PRAAx] le one g) (hgb : Γ ⊢[PRAAx] le g b)
    (ha : Γ ⊢[PRAAx] gap g a b) (hp : Γ ⊢[PRAAx] le (num 7) p) (hd : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (cutoff (stride one g) t) M) (hN : Γ ⊢[PRAAx] le (cutoff (stride one b) t) N) :
    Γ ⊢[PRAAx] distanceBounded (sum (residueBody weightBody) M (parameters q d c (weightData l K p a b u v den)))
      (sum (residueBody weightBody) N (parameters q d c (weightData l K p a b u v den)))
      (num 4*(residueCap q b*stride one b)) (unit t) := by
  have hs : Γ ⊢[PRAAx] le (stride one g) (stride one b) := by ipra_le! with [hgb] using [stride]
  have hc : Γ ⊢[PRAAx] le (residueCap q g) (residueCap q b) :=
    mul_le_mul_right _ (mul_le_mul_right _ hs)
  ipra_radius_mono (residue_tail_at_gap q d c l K p a b g u v den M N t hb hg ha hp hd hM
    (le_trans (unit_monotone (mul_le_mul_left t hs)) hN))

/-- The original strip `b < a` always gives rate `b`. -/
theorem denominator_gap {a b : PTm n} (ha : Γ ⊢[PRAAx] lt b a) : Γ ⊢[PRAAx] gap b a b :=
  .andI (le_of_lt ha) (by ipra_le! with [mul_le_mul_left b ha])

/-- One term `w(N)·Y` with `|Y| ≤ Cb` at a dyadic level `r' ≥ r`. -/
theorem entry_at_level (Y Cb l K p a b u v den N r r' : PTm n)
    (hY : Γ ⊢[PRAAx] bounded Y Cb one)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) (order : Γ ⊢[PRAAx] le r r')
    (height : Γ ⊢[PRAAx] le (cutoff (stride one b) r') N)
    (width : Γ ⊢[PRAAx] le (binaryLength N) (stride one b*succ r')) :
    Γ ⊢[PRAAx] bounded (qmul (entryWeight l K p a b u v den N) Y) ((stride one b*num 65)*Cb) (N*unit r) :=
  entry_at_level_with_rate Y Cb l K p a b b u v den N r r' hY hb (denominator_gap ha) hp hd order height width

/-- One term of the residue sum, at any dyadic level. -/
theorem row_point (q d c l K p a b u v den i r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) (hN : Γ ⊢[PRAAx] le (cutoff (stride one b) r) (succ i)) :
    Γ ⊢[PRAAx] bounded (inst2 (residueBody weightBody) i (parameters q d c (weightData l K p a b u v den)))
      (residueCap q b) (succ i*unit r) :=
  row_point_at_gap q d c l K p a b b u v den i r hb hb (denominator_gap ha) hp hd hN

/-- **Dyadic rows.** The residue body decays at rate `2b` with constant `residueCap q b`. -/
theorem residue_rows (q d c l K p a b u v den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] rows (residueBody weightBody) (parameters q d c (weightData l K p a b u v den))
      (stride one b) (residueCap q b) :=
  residue_rows_at_gap q d c l K p a b b u v den hb hb (denominator_gap ha) hp hd

/-- **Tail.** Two residue sums with cutoffs beyond `2^{2b·t}` differ by at most
`4·residueCap q b·2b/2^t`. -/
theorem residue_tail (q d c l K p a b u v den M N t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (cutoff (stride one b) t) M) (hN : Γ ⊢[PRAAx] le (cutoff (stride one b) t) N) :
    Γ ⊢[PRAAx] distanceBounded (sum (residueBody weightBody) M (parameters q d c (weightData l K p a b u v den)))
      (sum (residueBody weightBody) N (parameters q d c (weightData l K p a b u v den)))
      (num 4*(residueCap q b*stride one b)) (unit t) :=
  residue_tail_at_gap q d c l K p a b b u v den M N t hb hb (denominator_gap ha) hp hd hM hN

#print axioms residue_tail_at_gap
#print axioms residue_tail_short
#print axioms residue_tail

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinTwistTail
