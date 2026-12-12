import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialTruncation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryGerms

/-! Translate a single finite correction polynomial by half a unit
per stage. Truncation in the local coordinates has a cost independent
of the degree of the original polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open AnchorGermTruncation (truncatedTable truncated_length truncationClose truncated_overlap)
open FinitePolePilotChain (diskCap disk_cap_at)
open FinitePolePilotTransfer (chartOverlap)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (evaluate qadd qmul qzero)
open GaussianRationalMetric (bounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr)
open LogDerivGermOverlap (point_identity)
open RHContourInitialTruncation (evaluation geometric close)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def full (P D t : PTm n) := translated P D (radiusPoint t two)
def chart (P D t d : PTm n) := truncatedTable (full P D t) D d

ipra_subst full
ipra_subst chart

theorem size (P D t d : PTm n) : Γ ⊢[PRAAx] length (chart P D t d) ≐ succ d :=
  truncated_length _ _ _

theorem start (P D z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D) :
    Γ ⊢[PRAAx] evaluate (chart P D zero D) z ≐ evaluate P z := by
  let Q := full P D zero
  have hQ : Γ ⊢[PRAAx] length Q ≐ succ D := translated_length _ _ _
  refine (GaussianPolynomialLowPrefix.original_evaluation Q D D z (le_refl _)).eqTrans ?_
  refine (GaussianBivariatePowerExpansion.evaluate_power_sum Q D z hQ).eqSymm.eqTrans ?_
  refine (translation_evaluation P D (radiusPoint zero two) z hP).eqTrans ?_
  exact evaluation _ _ _ (by ipra_gauss_eq using [radiusPoint,radiusNumerator])

theorem cap (P D T t A : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (ht : Γ ⊢[PRAAx] le t T)
    (outer : Γ ⊢[PRAAx] diskCap P (T+num 128) one A one) :
    Γ ⊢[PRAAx] diskCap (full P D t) (num 128) one A one := by
  unfold diskCap
  ipra_enter [hz] with [hP,ht,outer] using [subst_length]
  ipra_scope z sh Δ shifting [t,T]
  change Δ ⊢[PRAAx] le t' T' at ht
  have ht' : Δ ⊢[PRAAx] bounded (radiusPoint t' two) T' one :=
    bounded_radius_mono _ _ _ _ _ Common.one_le_two (le_refl _)
      (by ipra_le! with [ht]) (radius_bounded t' two Common.one_le_two)
  exact bound_congr (translation_evaluation _ _ (radiusPoint t' two) z hP).eqSymm
    (.eqRefl _) (.eqRefl _) (disk_cap_at _ _ _ _ _ _ outer
      (MetricTactics.bounded_sum_same (le_refl _) ht' hz))

private theorem uniform (P D d A : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hd : Γ ⊢[PRAAx] le d D) (outer : Γ ⊢[PRAAx] diskCap P (num 128) one A one) :
    Γ ⊢[PRAAx] diskCap (truncatedTable P D d) (num 32) one (A+A*two) one := by
  unfold diskCap
  ipra_enter [hz] with [hP,hd,outer] using [subst_length]
  have trunc := geometric _ _ _ _ _ two (num 32) (var 0) hP hd (by ipra_pos) (le_refl _)
    (by ipra_le!) outer hz
  have small := GaussianRationalDistanceOrder.distance_radius_mono_den (le_refl _)
    (unit_positive _) trunc
  have big := disk_cap_at _ _ _ _ _ (var 0) outer (by ipra_radius_mono hz)
  ipra_metric_chain [small,big]

theorem disk (P D T t d A : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (ht : Γ ⊢[PRAAx] le t T) (hd : Γ ⊢[PRAAx] le d D)
    (outer : Γ ⊢[PRAAx] diskCap P (T+num 128) one A one) :
    Γ ⊢[PRAAx] diskCap (chart P D t d) (num 32) one (A+A*two) one :=
  uniform _ _ _ _ (translated_length _ _ _) hd (cap _ _ _ _ _ hP ht outer)

private theorem full_overlap (P D t e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D) :
    Γ ⊢[PRAAx] chartOverlap (full P D (succ t)) (full P D t) e := by
  unfold chartOverlap
  ipra_enter [_hv] with [hP] using [subst_length]
  ipra_scope v sh Δ shifting [P,D,t,e]
  let w := qmul (radiusPoint one (num 8)) v
  let u := qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)
  have step : Δ ⊢[PRAAx] qadd (radiusPoint t' two) LogDerivGermOverlap.half ≐ radiusPoint (succ t') two :=
    (radius_add_same t' one two Common.one_le_two).eqTrans (radius_congr (succ_eq_add_one _).eqSymm (.eqRefl _))
  have move : Δ ⊢[PRAAx] qadd (radiusPoint (succ t') two) w ≐ qadd (radiusPoint t' two) u := by
    ipra_rw [← step,← point_identity v]
    ipra_gauss_eq
  have eq := (translation_evaluation P' D' (radiusPoint (succ t') two) w hP).eqTrans
    ((evaluate_congr (.eqRefl _) move).eqTrans (translation_evaluation P' D' (radiusPoint t' two) u hP).eqSymm)
  exact distance_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_same (unit_positive e') (zero_le one) (distance_refl_zero _ _ (unit_positive e')))

private theorem near (P D T t d A e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (ht : Γ ⊢[PRAAx] le t T) (hd : Γ ⊢[PRAAx] le d D)
    (outer : Γ ⊢[PRAAx] diskCap P (T+num 128) one A one)
    (paid : Γ ⊢[PRAAx] le (A*two*unit e) (pw (num 128) (succ d))) :
    Γ ⊢[PRAAx] truncationClose (full P D t) D d e := by
  have localCap := cap _ _ _ _ _ hP ht outer
  unfold truncationClose
  ipra_enter [hz] with [hd,localCap,paid]
  exact close _ _ _ _ _ _ _ (translated_length _ _ _) hd (by ipra_le!) localCap paid hz

theorem overlap (P D T t d d' A e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (ht : Γ ⊢[PRAAx] lt t T) (hd : Γ ⊢[PRAAx] le d D) (hd' : Γ ⊢[PRAAx] le d' d)
    (outer : Γ ⊢[PRAAx] diskCap P (T+num 128) one A one)
    (paid : Γ ⊢[PRAAx] le (A*two*unit (succ (succ e))) (pw (num 128) (succ d'))) :
    Γ ⊢[PRAAx] chartOverlap (chart P D (succ t) d') (chart P D t d) e :=
  truncated_overlap _ _ _ _ _ _ _ (full_overlap P D t _ hP)
    (near _ _ _ _ _ _ _ hP ht (le_trans hd' hd) outer paid)
    (near _ _ _ _ _ _ _ hP (le_of_lt ht) hd outer
      (le_trans paid (pw_le_pw_exp (by ipra_pos) (Common.succ_le_succ hd'))))

#print axioms start
#print axioms disk
#print axioms overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourCorrectionChart
