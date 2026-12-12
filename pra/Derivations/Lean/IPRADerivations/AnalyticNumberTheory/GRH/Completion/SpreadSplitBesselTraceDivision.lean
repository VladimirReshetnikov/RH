import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRemainderTrace
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselScalarError

/-! A bound on the unnormalized difference of the two traces
gives a bound for the character after division by d. The target
is arbitrary and the estimate requires no rounding hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 315000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors field nonempty)
open SpreadDualVolume (dimension subst_dimension)
open LeanProofs.IPRA.Analysis
open SpreadLevelScale (coefficient)
open SpreadClassPairing (character character_at coeff hermitian_star model_trace symmetrize)
open SpreadGramError (inner subst_inner sub_congr subst_centered)
open SpreadMatrixTrace (tr subst_tr)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open GaussianRationalHorner (qadd qmul subst_qadd subst_qmul)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_add positive_multiply positive_natural
  positive_congr subst_positive)
open SpreadMatrixCompression (subst_energy)
open SpreadClassPairing (average average_at orbit_at)
open SpreadClassMass (matchesAt inner_eq pick pick_at repack repack_at
  selected_pair pred_pos)
open Dilation (selector key select_at subst_key)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalConjugation (point_bound)
open GaussianRationalRoundedPower (distance_mul_left_one)
open SpreadGramError (mixed_at)
open SpreadGramError (unitFraction)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalRoundedPower (distance_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem divide_error (d x y B W : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hw : Γ ⊢[PRAAx] le one W)
    (e : Γ ⊢[PRAAx] distanceBounded (qmul (naturalPoint d) x) (qmul (naturalPoint d) y) (d*B) W) :
    Γ ⊢[PRAAx] distanceBounded x y B W := by
  have h := distance_mul_left hd hw (fraction_bound d hd) e
  refine distance_radius_mono _ _ _ _ _ _ (Common.one_le_mul d W hd hw) hw ?_
    (bound_congr (q' := qsub x y) ?_ (.eqRefl _) (.eqRefl _) h)
  · ipra_le!
  · unfold unitFraction naturalPoint
    ipra_gauss_eq with [hd]

def traceDifference (A E : PTm 2) (d a h i : PTm n) :=
  qsub (tr (inst2 A i a) d) (point (tr (inst2 E i h) d))

ipra_subst traceDifference

def traceErrors (A E Y : PTm 2) (G d a h y B W : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift G) ⟶
    distanceBounded (traceDifference A E (Syn.shift d) (Syn.shift a) (Syn.shift h) (var 0))
      (qmul (naturalPoint (Syn.shift d)) (inst2 Y (var 0) (Syn.shift y)))
      (Syn.shift d*Syn.shift B) (Syn.shift W))

ipra_subst traceErrors [Syn.subst_shift,Syn.shift_subst]

theorem trace_errors (A E Y : PTm 2) (G d a h y B W : PTm n)
    (hd : Γ ⊢[PRAAx] le one d) (hw : Γ ⊢[PRAAx] le one W)
    (e : Γ ⊢[PRAAx] traceErrors A E Y G d a h y B W) :
    Γ ⊢[PRAAx] closeMeans (character (remainderModel A E)) Y G B W (pairT d (rawData d a h)) y := by
  unfold closeMeans
  ipra_enter [hi] with [hd,hw] using [subst_rawData,subst_distanceBounded]
  have t := e.allOpen.wk.impE hi
  exact divide_error _ _ _ _ _ hd hw (distance_congr (remainder_trace A E _ _ _ _ hd)
    (.eqRefl _) (.eqRefl _) (.eqRefl _) t)

#print axioms divide_error
#print axioms trace_errors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
