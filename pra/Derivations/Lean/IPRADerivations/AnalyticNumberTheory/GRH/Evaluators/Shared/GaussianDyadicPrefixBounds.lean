import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Shared.GaussianDyadicRowTail
import IPRADerivations.Analysis.RationalArithmetic.Representations.GaussianRationalReconstruction

/-! Bounds for any pair of positive Dirichlet cutoffs, including a
coarser estimate when a complementary divisor cutoff has become zero. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianDyadicPrefixBounds

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono_same)
open GaussianRationalFiniteSum (sum sum_index_congr sum_canonical)
open GaussianScalarExponentialProductTail (sum_bound termsBounded)
open GaussianDyadicRowTail (rows cutoff row_at subst_rows finite_tail_linear)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cutoff_zero (b : PTm n) : Γ ⊢[PRAAx] cutoff b zero ≐ one :=
  (congrAp2 powF (zero_mul b) (.eqRefl two)).eqTrans (pw_zero two)

theorem entry_bound (w : PTm 2) (x b A i : PTm n) (h : Γ ⊢[PRAAx] rows w x b A) :
    Γ ⊢[PRAAx] bounded (inst2 w i x) A one := by
  have val := row_at w x b A zero i h (le_congr (cutoff_zero b).eqSymm (.eqRefl _) (Common.one_le_succ i))
  exact bounded_radius_mono_den (le_refl one) (positive_product _ _ (Common.one_le_succ i) (unit_positive zero)) val

private theorem first_bound (w : PTm 2) (x b A : PTm n) (h : Γ ⊢[PRAAx] rows w x b A) :
    Γ ⊢[PRAAx] distanceBounded (sum w one x) qzero A one := by
  have terms : Γ ⊢[PRAAx] termsBounded w one x A one := by
    refine .allI (.impI ?_)
    let sh (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    let Δ := lt i one :: Γ.map Fm.shift
    have valid : Δ ⊢[PRAAx] rows w (sh x) (sh b) (sh A) := by
      simpa only [sh,Fm.shift,Syn.shift,subst_rows] using h.shift.wk
    simpa only [i,Δ,sh,Syn.shift,one,PTm.subst_succ,PTm.subst_zero] using entry_bound w (sh x) (sh b) (sh A) i valid
  have norm := sum_bound w one x A one (le_refl one) terms
  exact bound_congr (qsub_zero_right _ (sum_canonical w one x)).eqSymm (one_mul A) (.eqRefl _) norm

def cap (A rate : PTm n) : PTm n := A+two*(A*unit rate)
ipra_subst cap [GaussianCoefficientNameBounds.subst_unit]

def capLinear (A rate : PTm n) : PTm n := A+two*(A*rate)
ipra_subst capLinear

theorem anchor_linear (w : PTm 2) (x b A M : PTm n) (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] rows w x b A) :
    Γ ⊢[PRAAx] distanceBounded (sum w M x) (sum w one x) (capLinear A b) one := by
  refine .orE (zero_or_succ M) ?_ ?_
  · let Δ := (M ≐ zero) :: Γ
    have reader := (sum_index_congr (Γ := Δ) w Prf.hyp0 (.eqRefl x)).eqTrans (GaussianRationalFiniteSum.sum_zero w x)
    have first := distance_symmetric _ _ _ _ (le_refl one) (first_bound (Γ := Δ) w x b A h.wk)
    exact distance_radius_mono_same (le_refl _) (le_add_right A _) (distance_congr reader.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) first)
  · have hm := Common.one_le_of_pos (Prf.hyp0 : (M ≐ succ (pred M)) :: Γ ⊢[PRAAx] _)
    have base := cutoff_zero (Γ := (M ≐ succ (pred M)) :: Γ) b
    have dist := finite_tail_linear w x b A M zero hb.wk (le_congr base.eqSymm (.eqRefl _) hm) h.wk
    exact distance_radius_mono_same (le_refl _) (le_add_left _ A)
      (distance_congr (.eqRefl _) (sum_index_congr w base (.eqRefl x)) (.eqRefl _) (pw_zero two) dist)

/-- All prefixes stay in one bounded set, including the empty prefix. -/
theorem any_pair_linear (w : PTm 2) (x b A M N : PTm n) (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] rows w x b A) :
    Γ ⊢[PRAAx] distanceBounded (sum w M x) (sum w N x) (two*capLinear A b) one := by
  have a := anchor_linear w x b A M hb h
  have z := distance_symmetric _ _ _ _ (le_refl one) (anchor_linear w x b A N hb h)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (le_refl one) a z)

/-- Both endpoints may vary beyond one fixed dyadic cutoff. -/
theorem after_cutoff_linear (w : PTm 2) (x b A M N t : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] rows w x b A) (hm : Γ ⊢[PRAAx] le (cutoff b t) M) (hn : Γ ⊢[PRAAx] le (cutoff b t) N) :
    Γ ⊢[PRAAx] distanceBounded (sum w M x) (sum w N x) (num 4*(A*b)) (unit t) := by
  have a := finite_tail_linear w x b A M t hb hm h
  have z := distance_symmetric _ _ _ _ (unit_positive t) (finite_tail_linear w x b A N t hb hn h)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive t) a z)


private theorem rate_le_dyadic (rate : PTm n) : Γ ⊢[PRAAx] le rate (unit rate) :=
  le_trans (le_succ_self rate) (RationalClosure.succ_le_two_pow rate)

theorem cap_linear_le (A rate : PTm n) : Γ ⊢[PRAAx] le (capLinear A rate) (cap A rate) :=
  add_le_add_left A (mul_le_mul_left two (mul_le_mul_left A (rate_le_dyadic rate)))

theorem anchor (w : PTm 2) (x b A M : PTm n) (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] rows w x b A) :
    Γ ⊢[PRAAx] distanceBounded (sum w M x) (sum w one x) (cap A b) one :=
  distance_radius_mono_same (le_refl _) (cap_linear_le A b) (anchor_linear w x b A M hb h)

theorem any_pair (w : PTm 2) (x b A M N : PTm n) (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] rows w x b A) :
    Γ ⊢[PRAAx] distanceBounded (sum w M x) (sum w N x) (two*cap A b) one :=
  distance_radius_mono_same (le_refl _) (mul_le_mul_left two (cap_linear_le A b))
    (any_pair_linear w x b A M N hb h)

theorem after_cutoff (w : PTm 2) (x b A M N t : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] rows w x b A) (hm : Γ ⊢[PRAAx] le (cutoff b t) M) (hn : Γ ⊢[PRAAx] le (cutoff b t) N) :
    Γ ⊢[PRAAx] distanceBounded (sum w M x) (sum w N x) (num 4*(A*unit b)) (unit t) :=
  distance_radius_mono_same (unit_positive t) (mul_le_mul_left (num 4) (mul_le_mul_left A (rate_le_dyadic b)))
    (after_cutoff_linear w x b A M N t hb h hm hn)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.GaussianDyadicPrefixBounds
