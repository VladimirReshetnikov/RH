import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerClassSum
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianDyadicPrefixBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedPrimePowerConvolution

/-!
# The tail of the progression sum right of one

The class sum of `StageOneOverlapClassSum` is `Σ_{i < X} w(i+1)·progressionValue q (i+1)`, the body
`progressionBody weightBody` at the packed parameters `parameters q c (weightData l K p a b u v den)`,
where `w(t) = logWeight l t · weightedPhase K p a b u v den t` is the sampled `Λ(t)·t^{-s}` at
`s = a/b + i·(u−v)/den`. For `b < a` (real part at least `1 + 1/b`) its terms decay like
`log t · t^{-1-1/b}`; this module turns that into the dyadic row bound of
`GaussianDyadicRowTail` and a tail estimate between two cutoffs.

* `entry_at_level`: at a dyadic level `r' ≥ r` with `t ≥ 2^{2b·r'}` and `binaryLength t ≤ 2b(r'+1)`,
  `|w(t)·progressionValue q t| ≤ rowCap q b / (t·2^r)`, `rowCap q b = 2b·65·(count q + 1)`.
* `progression_rows`: the body satisfies `rows … (2b) (rowCap q b)`: every term at an index
  `t ≥ 2^{2b·r}` is at most `rowCap q b/(t·2^r)`.
* `progression_tail`: for two cutoffs `M, N ≥ 2^{2b·t}` the two finite class sums differ by at
  most `4·rowCap q b·2b / 2^t`.

The estimates use only `b < a`, `p ≥ 7` and `den ≥ 1`; no clock condition on `K` is needed (the
real weight is bounded through its root clock at every `K`).

Not proved here: nothing is said about how large the cutoffs of the class sum and of the Mellin
quadrature are; `progression_tail` needs both to be at least `2^{2b·t}`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgeTail

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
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
open PrimeRemainderComplexFiniteEuler (weightBody weightData weight_at entryWeight subst_weightData)
open PrimeRemainderEulerCharacterFubini (parameters subst_parameters)
open PrimeWindowTowerOrthogonality (progressionBody progression_body_at)
open RawCharacterFractionalLogWeight (stride subst_stride)
open RawCharacterRightStripTail (weighted_phase_of_weight fraction_weight)
open RetainedCharacterProgressionColumn (progressionValue residueBit)
open RetainedEulerWeightedProduct (logWeight)
open RetainedPrimePowerConvolution (log_weight_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The row constant of the class sum: `2b·65·(count q + 1)`. -/
def rowCap (q b : PTm n) : PTm n := (stride one b*num 65)*succ (count q)

ipra_subst rowCap [subst_stride,subst_count,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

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

/-- `|progressionValue q t| ≤ count q + 1`. -/
theorem progression_value_bound (q t : PTm n) :
    Γ ⊢[PRAAx] bounded (progressionValue q t) (succ (count q)) one := by
  unfold progressionValue residueBit
  exact bounded_radius_mono_one
    (le_congr (.eqRefl _) (Common.mul_one_right _) (mul_le_mul_left _ (Common.eqb_le_one _ _)))
    (CharacterPiRadius.natural_point_bounded _)

/-- One term of the class sum at a dyadic level `r' ≥ r`. -/
theorem entry_at_level (q l K p a b u v den N r r' : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) (order : Γ ⊢[PRAAx] le r r')
    (height : Γ ⊢[PRAAx] le (cutoff (stride one b) r') N)
    (width : Γ ⊢[PRAAx] le (binaryLength N) (stride one b*succ r')) :
    Γ ⊢[PRAAx] bounded (qmul (entryWeight l K p a b u v den N) (progressionValue q N)) (rowCap q b) (N*unit r) := by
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
  have pv := progression_value_bound (Γ := Γ) q N
  have prod := bounded_product _ _ _ _ _ _ hD (le_refl one) (bounded_product_one_left hD lw wp) pv
  have w1 : Γ ⊢[PRAAx] le (binaryLength N) (stride one b*unit r') :=
    le_trans width (mul_le_mul_left _ (RationalClosure.succ_le_two_pow r'))
  have w2 : Γ ⊢[PRAAx] le (unit r) (unit r') := unit_monotone order
  have step : Γ ⊢[PRAAx] le (((binaryLength N*num 65)*succ (count q))*(N*unit r))
      (((stride one b*unit r')*num 65*succ (count q))*(N*unit r')) :=
    AnalyticNumberTheory.PhiLower.le_mul_mono
      (mul_le_mul_right _ (mul_le_mul_right (num 65) w1)) (mul_le_mul_left N w2)
  have pad : Γ ⊢[PRAAx] le (((stride one b*unit r')*num 65*succ (count q))*(N*unit r'))
      (num 64*(((stride one b*unit r')*num 65*succ (count q))*(N*unit r'))) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ h64)
  have split : Γ ⊢[PRAAx] num 64*(((stride one b*unit r')*num 65*succ (count q))*(N*unit r')) ≐
      rowCap q b*(((N*unit (r'+r'))*num 64)*one) := by
    have e : Γ ⊢[PRAAx] unit (r'+r') ≐ unit r'*unit r' := pw_add two r' r'
    refine (show Γ ⊢[PRAAx] num 64*(((stride one b*unit r')*num 65*succ (count q))*(N*unit r')) ≐
        ((stride one b*num 65)*succ (count q))*(((N*(unit r'*unit r'))*num 64)*one) by ipra_ring).eqTrans ?_
    exact congrMul (.eqRefl _) (congrMul (congrMul (congrMul (.eqRefl N) e.eqSymm) (.eqRefl _)) (.eqRefl _))
  have rad : Γ ⊢[PRAAx] le (((binaryLength N*num 65)*succ (count q))*(N*unit r))
      (rowCap q b*(((N*unit (r'+r'))*num 64)*one)) :=
    le_trans step (le_congr (.eqRefl _) split pad)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hD (le_refl one))
    (positive_product _ _ hN (unit_positive r)) rad prod

/-- One term of the class sum, at any dyadic level. -/
theorem row_point (q c l K p a b u v den i r : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) (hN : Γ ⊢[PRAAx] le (cutoff (stride one b) r) (succ i)) :
    Γ ⊢[PRAAx] bounded (inst2 (progressionBody weightBody) i (parameters q c (weightData l K p a b u v den)))
      (rowCap q b) (succ i*unit r) := by
  have read : Γ ⊢[PRAAx] inst2 (progressionBody weightBody) i (parameters q c (weightData l K p a b u v den)) ≐
      qmul (entryWeight l K p a b u v den (succ i)) (progressionValue q (succ i)) :=
    (progression_body_at weightBody i q c (weightData l K p a b u v den)).eqTrans
      (qmul_congr (weight_at l K p a b u v den i) (.eqRefl _))
  refine bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) ?_
  have hS : Γ ⊢[PRAAx] le one (stride one b) := positive_product _ _ Common.one_le_two hb
  have cover := bit_length_bound (succ i) (stride one b) (Common.one_le_succ i) hS
  refine .orE (le_total (quo (pred (binaryLength (succ i))) (stride one b)) r) ?_ ?_
  · exact entry_at_level q l K p a b u v den (succ i) r r hb.wk ha.wk hp.wk hd.wk (le_refl _) hN.wk
      (le_trans cover.andE₂.wk (mul_le_mul_left _ (Order.succ_le_succ Prf.hyp0)))
  · exact entry_at_level q l K p a b u v den (succ i) r _ hb.wk ha.wk hp.wk hd.wk Prf.hyp0
      cover.andE₁.wk cover.andE₂.wk

/-- **Dyadic rows.** The class-sum body decays at rate `2b` with constant `rowCap q b`. -/
theorem progression_rows (q c l K p a b u v den : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den) :
    Γ ⊢[PRAAx] rows (progressionBody weightBody) (parameters q c (weightData l K p a b u v den))
      (stride one b) (rowCap q b) := by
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
  have point := row_point (sh q) (sh c) (sh l) (sh K) (sh p) (sh a) (sh b) (sh u) (sh v) (sh den) i r
    hb' ha' hp' hd' (Prf.hyp0 : Δ ⊢[PRAAx] _)
  simpa only [i,r,Δ,sh,Syn.shift,subst_parameters,subst_weightData,subst_rowCap,subst_stride,subst_cutoff,
    GaussianCoefficientNameBounds.subst_unit,subst_count,Syn.subst_var,one,PTm.subst_zero,PTm.subst_succ,
    PTm.subst_mul,PTm.subst_num] using point

/-- **Tail.** Two class sums with cutoffs beyond `2^{2b·t}` differ by at most
`4·rowCap q b·2b/2^t`. -/
theorem progression_tail (q c l K p a b u v den M N t : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a) (hp : Γ ⊢[PRAAx] le (num 7) p)
    (hd : Γ ⊢[PRAAx] le one den)
    (hM : Γ ⊢[PRAAx] le (cutoff (stride one b) t) M) (hN : Γ ⊢[PRAAx] le (cutoff (stride one b) t) N) :
    Γ ⊢[PRAAx] distanceBounded (sum (progressionBody weightBody) M (parameters q c (weightData l K p a b u v den)))
      (sum (progressionBody weightBody) N (parameters q c (weightData l K p a b u v den)))
      (num 4*(rowCap q b*stride one b)) (unit t) :=
  after_cutoff_linear _ _ _ _ M N t (positive_product _ _ Common.one_le_two hb)
    (progression_rows q c l K p a b u v den hb ha hp hd) hM hN

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.MellinBridgeTail
