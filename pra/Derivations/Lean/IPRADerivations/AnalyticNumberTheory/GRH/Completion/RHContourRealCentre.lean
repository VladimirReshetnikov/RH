import IPRADerivations.Analysis.Polynomials.Translation.ChartOverlap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealPath
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RealSegmentVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepClosedForm
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics
import IPRADerivations.Foundations.MonusBounds

/-! Real chart coordinates for the positive Mellin continuation.
The polynomial coordinate changes the physical exponent by one half
of its chart scale at each step. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealCentre

open_ipra
open LeanProofs.IPRA.Analysis
open ChangedLevelGridMesh (subst_centeredVertex)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply radius_congr)
open GaussianRationalHorner (canonical qadd qmul)
open GaussianRationalMetric (bounded qnegative qsub)
open GaussianRationalReciprocal (bounded_negative)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open MarginStepClosedForm (lift_subst)
open LeanProofs.IPRA.Foundations.MonusBounds (le_monus_of_add_le)
open MarginStepPropagation (lift)
open QuadraticRightBoxGrid (centeredVertex)
open QuarticTaylorCoefficientProgram (anchor)
open RealSegmentVertex (vertex_congr real_vertex_canonical real_vertex_bound real_step)
open RHContourRealPath (start scale steps scale_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator (W E D : PTm n) := two*scale W E D

def index (W E D : PTm n) := start W*(two*E*D)

def lastIndex (W C D : PTm n) := ((two*C+one)*W)*D

def direction (W E D : PTm n) := qnegative (radiusPoint one (scale W E D))

def point (J W E D t : PTm n) :=
  centeredVertex J (denominator W E D) zero (monus (index W E D) t) zero

def centres (J W E D : PTm 1) : PTm 2 :=
  point (lift J) (lift W) (lift E) (lift D) (var 0)

ipra_subst denominator
ipra_subst index
ipra_subst point

theorem point_at (J W E D : PTm 1) (t x : PTm n) :
    inst2 (centres J W E D) t x = point (inst1 J x) (inst1 W x) (inst1 E x) (inst1 D x) t := by
  simp [centres, inst2, subst_point, lift_subst]

theorem index_split (W C E D : PTm n) (hE : Γ ⊢[PRAAx] le one E) (hC : Γ ⊢[PRAAx] le C E) :
    Γ ⊢[PRAAx] index W E D ≐ steps W C E D+lastIndex W C D := by
  have room : Γ ⊢[PRAAx] le ((two*C+one)*W) (start W*(two*E)) := by
    ipra_le! with [mul_le_mul_right W hE,mul_le_mul_right W hC] using [start]
  have expanded : Γ ⊢[PRAAx] index W E D ≐ (start W*(two*E))*D := by
    unfold index
    ipra_ring
  refine expanded.eqTrans ?_
  ipra_rw [eq_add_of_le room]
  unfold steps lastIndex
  ipra_ring

theorem position (J W C E D t : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] le C E) (half : Γ ⊢[PRAAx] le E (two*C+one))
    (ht : Γ ⊢[PRAAx] le t (steps W C E D)) :
    Γ ⊢[PRAAx] canonical (point J W E D t) ⋏ bounded (point J W E D t)
      (monus (num 8*anchor J) (num 4)) (num 8) := by
  have hS : Γ ⊢[PRAAx] le one (denominator W E D) := by
    ipra_pos with [scale_positive W E D hW hE hD] using [denominator]
  have tail : Γ ⊢[PRAAx] le (lastIndex W C D) (monus (index W E D) t) :=
    le_monus_of_add_le (by ipra_le! with [index_split W C E D hE hC,ht])
  have half' : Γ ⊢[PRAAx] le (denominator W E D) (two*lastIndex W C D) := by
    ipra_le! with [mul_le_mul_right (W*D) half] using [denominator,scale,lastIndex]
  have low := le_trans half' (mul_le_mul_left two tail)
  have high : Γ ⊢[PRAAx] le (index W E D) (num 4*denominator W E D) := by
    ipra_le! with [mul_le_mul_right (two*E*D) hW] using [index,start,denominator,scale]
  exact .andI (real_vertex_canonical _ _ _ hS)
    (real_vertex_bound _ _ _ hS low (le_trans (Common.monus_le_self _ _) high))

theorem direction_bound (W E D : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] bounded (direction W E D) one (scale W E D) :=
  have hV := scale_positive W E D hW hE hD
  bounded_negative _ _ _ hV (radius_bounded one _ hV)

theorem step (J W C E D t : PTm n)
    (hW : Γ ⊢[PRAAx] le one W) (hE : Γ ⊢[PRAAx] le one E) (hD : Γ ⊢[PRAAx] le one D)
    (hC : Γ ⊢[PRAAx] le C E) (ht : Γ ⊢[PRAAx] lt t (steps W C E D)) :
    Γ ⊢[PRAAx] qadd (point J W E D t) (qmul (direction W E D) ChartOverlap.half) ≐
      point J W E D (succ t) := by
  have hV := scale_positive W E D hW hE hD
  have hS : Γ ⊢[PRAAx] le one (denominator W E D) := by ipra_pos with [hV] using [denominator]
  have before : Γ ⊢[PRAAx] lt t (index W E D) :=
    lt_of_lt_of_le ht (le_congr (.eqRefl _) (index_split W C E D hE hC).eqSymm (le_add_right _ _))
  have prod' : Γ ⊢[PRAAx] qmul (direction W E D) ChartOverlap.half ≐
      qnegative (radiusPoint one (denominator W E D)) := by
    unfold direction ChartOverlap.half
    refine Prf.eqTrans (show Γ ⊢[PRAAx] _ ≐ qnegative
      (qmul (radiusPoint one two) (radiusPoint one (scale W E D))) by ipra_gauss_eq) ?_
    exact MetricTactics.qnegative_congr
      ((radius_multiply one two one _ Common.one_le_two hV).eqTrans
        (radius_congr (one_mul one) (.eqRefl _)))
  have diff : Γ ⊢[PRAAx] qadd (point J W E D t) (qnegative (radiusPoint one (denominator W E D))) ≐
      qsub (point J W E D t) (radiusPoint one (denominator W E D)) := by ipra_gauss_eq
  refine (qadd_congr (.eqRefl _) prod').eqTrans (diff.eqTrans ?_)
  exact (qsub_congr (vertex_congr (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (Common.monus_succ_of_lt before) (.eqRefl _)) (.eqRefl _)).eqTrans
      (real_step J (denominator W E D) _ hS)

#print axioms index_split
#print axioms position
#print axioms step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealCentre
