import IPRADerivations.AnalyticNumberTheory.GRH.Perron.Schedule.RetainedRightPerronRamp
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalContourGeometry
import IPRADerivations.Analysis.Series.ReciprocalSquares.GaussianScaledReciprocalSquareInterval
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.GaussianRationalFiniteSumReversal
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaProductValue
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-! Reciprocal-square decay of the original scalar Perron mesh away
from ordinate zero, with a finite tail bound on its positive side. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronTail

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open GaussianRationalHorner (qadd)
open GaussianRationalSyntheticDivision (qadd_congr qsub_congr)
open GaussianRationalSumAlgebra (qadd_associative)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalLowerBounds (lower lower_congr product_lower inverse_bound)
open GaussianRationalNaturalScale (natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianRationalFiniteSum (sum sum_index_congr termsEqual)
open GaussianScaledReciprocalSquareInterval (rows tail_bound)
open GaussianReciprocalSquareInterval (scaledRowsBoundedOn scaled_tail_bound_on)
open GaussianRationalFiniteSumReversal (reverseBody reverse_body_at sum_reverse)
open RetainedRightContourRootSum (mesh_point_succ kernelDenominator)
open RetainedRightContourKernelError (contour_step_bound)
open RetainedHorizontalContourGeometry (point_im_lower)
open RetainedRightPerronRamp (cutoffCell cutoffBody cutoffData subst_cutoffData cutoff_body_at cutoffWindow)
open ComplexQuarticVariation (weightedPhase weighted_phase_bound)
open RetainedPrimePowerEulerName (clock)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At large ordinate, the literal right kernel denominator has the
inverse-square lower bound even though the mesh denominator is unchanged. -/
theorem right_denominator_height_lower (h S H j : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    let a := ad j (S*H)
    Γ ⊢[PRAAx] lower (kernelDenominator h S H j) (h*(a*a)) (S*S) :=
  lower_congr (.eqRefl _) (by ipra_alg) (by ipra_alg)
    (product_lower _ _ _ (one*S) _ S (by ipra_metric_pos) hS
      (product_lower _ _ _ one _ S (by ipra_metric_pos) hS
        (GaussianEulerBetaProductValue.natural_point_lower h)
        (point_im_lower (two*S) S j (S*H) hS))
      (lower_congr (mesh_point_succ two S H j hS).eqSymm (.eqRefl _) (.eqRefl _)
        (point_im_lower ((succ two)*S) S j (S*H) hS)))

private theorem negative_power_bound (s S H j N : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] bounded (weightedPhase (clock s) (clock s) two one j (S*H) S N) (num 3) (pw N two) := by
  have hw := RawCharacterRightStripTail.square_weight (clock s) two one N (le_refl one) (by ipra_le!) hN
  ipra_radius_mono (weighted_phase_bound (clock s) (clock s) two one j (S*H) S N (.andI hN hS)) with [hw]

/-- The exact cell of a single-cutoff scalar observation decays with
both the Euler index and the original absolute ordinate. -/
theorem cutoff_cell_height_bound (p s B h S H j N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] le one (ad j (S*H))) :
    let a := ad j (S*H)
    Γ ⊢[PRAAx] bounded (cutoffCell p s B h S H j N)
      (num 9*pw B (num 3)*S) ((h*pw N two)*(a*a)) := by
  have inv := inverse_bound _ _ _ (by ipra_metric_pos) (by ipra_metric_pos)
    (right_denominator_height_lower h S H j hS)
  dsimp only [cutoffCell, RetainedRightPerronSeparation.scalarCell]
  ipra_bound_arith
    with [natScale_as_product (pw B (num 3)) (ComplexPhase.sample p B (S*H) j S),
      natural_point_bound (pw B (num 3)),
      ComplexPhaseMagnitude.sample_bound_three p B (S*H) j S (.andI hB hS),
      inv, contour_step_bound S hS, negative_power_bound s S H j N hS hN]

/-- Sum the actual single-cutoff cells from the first row strictly above
height `T/S` on the positive ordinate axis. -/
def positiveTail (p s B h S H T N r : PTm n) : PTm n :=
  sum cutoffBody r (cutoffData p s B h S H (S*H+succ T) N)

private theorem positive_offset (S H T i : PTm n) :
    Γ ⊢[PRAAx] ad ((S*H+succ T)+i) (S*H) ≐ succ (T+i) := by
  have e : Γ ⊢[PRAAx] (S*H+succ T)+i ≐ succ (T+i)+S*H := by ipra_ring
  exact (congrAdd ((congrMonus e (.eqRefl (S*H))).eqTrans (add_monus _ (S*H)))
    (by ipra_le! : Γ ⊢[PRAAx] le (S*H) ((S*H+succ T)+i))).eqTrans (add_zero _)

/-- A literal upper-tail bound, already summed in iPRA on the original
mesh. At `T = S*height`, the numerator's S cancels the mesh scale. -/
theorem positive_tail_bound (p s B h S H T N r : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] bounded (positiveTail p s B h S H T N r)
      (num 9*pw B (num 3)*S) ((h*pw N two)*T) := by
  refine tail_bound cutoffBody T r _ _ _ hT (by ipra_metric_pos) ?_
  unfold rows
  ipra_enter with [hB, hh, hS, hN] using [subst_cutoffData, subst_ap2, pw, two, one]
  have e := positive_offset (Γ := Γ.map Fm.shift) (Syn.shift S) (Syn.shift H) (Syn.shift T) (var 0)
  exact bound_congr (cutoff_body_at _ _ _ _ _ _ _ _ _).eqSymm (.eqRefl _)
    (congrMul (.eqRefl _) (congrMul e e))
    (cutoff_cell_height_bound _ _ _ _ _ _ _ _ hB hh hS hN (le_congr (.eqRefl one) e.eqSymm (Common.one_le_succ _)))

/-- The upper tail past the integer height T is bounded independently of the mesh. -/
theorem positive_tail_at_height (p s B h S H T N r : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T) :
    Γ ⊢[PRAAx] bounded (positiveTail p s B h S H (S*T) N r)
      (num 9*pw B (num 3)) ((h*pw N two)*T) := by
  ipra_radius_mono (positive_tail_bound p s B h S H (S*T) N r hB hh hS hN (by ipra_metric_pos))

/-- The original increasing indices of cells below ordinate `-T/S`. -/
def negativeTail (p s B h S H T N r : PTm n) : PTm n :=
  sum cutoffBody r (cutoffData p s B h S H (monus (S*H) (T+r)) N)

private theorem negative_offset (S H T r i : PTm n)
    (hfit : Γ ⊢[PRAAx] le (T+r) (S*H)) (hi : Γ ⊢[PRAAx] lt i r) :
    let j := monus (S*H) (T+r)+monus r (succ i)
    Γ ⊢[PRAAx] ad j (S*H) ≐ succ (T+i) := by
  have e : Γ ⊢[PRAAx] S*H ≐ succ (T+i)+(monus (S*H) (T+r)+monus r (succ i)) := by
    ipra_lc natEq (eq_add_of_le hfit) + natEq (eq_add_of_le hi)
  exact (congrAdd (le_congr (.eqRefl _) e.eqSymm (le_add_left _ _))
    ((congrMonus e (.eqRefl _)).eqTrans (add_monus _ _))).eqTrans (zero_add _)

/-- The matching lower finite tail, with reversal only inside the proof. -/
theorem negative_tail_bound (p s B h S H T N r : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h)
    (hS : Γ ⊢[PRAAx] le one S) (hN : Γ ⊢[PRAAx] le one N) (hT : Γ ⊢[PRAAx] le one T)
    (hfit : Γ ⊢[PRAAx] le (T+r) (S*H)) :
    Γ ⊢[PRAAx] bounded (negativeTail p s B h S H T N r)
      (num 9*pw B (num 3)*S) ((h*pw N two)*T) := by
  refine bound_congr (sum_reverse cutoffBody r _) (.eqRefl _) (.eqRefl _)
    (scaled_tail_bound_on (reverseBody cutoffBody) T r _ _ _ hT (by ipra_metric_pos) ?_)
  unfold scaledRowsBoundedOn
  ipra_enter [hin] with [hB, hh, hS, hN, hfit] using
    [GaussianRationalFiniteSumReversal.subst_data, subst_cutoffData, subst_ap2, pw, two, one]
  have e := negative_offset _ _ _ _ (var 0) hfit hin
  exact bound_congr ((reverse_body_at cutoffBody (var 0) _ _).eqTrans
      (cutoff_body_at _ _ _ _ _ _ _ _ _)).eqSymm (.eqRefl _)
    (congrMul (.eqRefl _) (congrMul e e))
    (cutoff_cell_height_bound _ _ _ _ _ _ _ _ hB hh hS hN (le_congr (.eqRefl one) e.eqSymm (Common.one_le_succ _)))

private def cutoffRange (p s B h S H a N r : PTm n) : PTm n :=
  sum cutoffBody r (cutoffData p s B h S H a N)

private theorem cutoff_range_congr (p s B h S H N : PTm n) {a b r t : PTm n}
    (ea : Γ ⊢[PRAAx] a ≐ b) (er : Γ ⊢[PRAAx] r ≐ t) :
    Γ ⊢[PRAAx] cutoffRange p s B h S H a N r ≐ cutoffRange p s B h S H b N t := by
  apply sum_index_congr cutoffBody er
  ipra_congr (cutoffData (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
    with [.eqRefl p,.eqRefl s,.eqRefl B,.eqRefl h,.eqRefl S,.eqRefl H,ea,.eqRefl N]

private theorem cutoff_range_split (p s B h S H a N r t : PTm n) :
    Γ ⊢[PRAAx] cutoffRange p s B h S H a N (r+t) ≐
      qadd (cutoffRange p s B h S H a N r) (cutoffRange p s B h S H (a+r) N t) := by
  refine (GaussianRationalMatrixFiniteSums.sum_split cutoffBody r t _).eqTrans (qadd_congr (.eqRefl _) ?_)
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ t (pairT r _) _ ?_
  unfold termsEqual
  ipra_enter [hi] using [subst_pairT, subst_cutoffData]
  clear hi
  exact ((GaussianRationalFiniteProduct.offset_at cutoffBody (Syn.shift r) (var 0) _).eqTrans
    (cutoff_body_at _ _ _ _ _ _ _ _ _)).eqTrans
    ((by ipra_congr (cutoffCell (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) : PTm 8)
        with [.eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, .eqRefl _, (add_assoc _ _ _).eqSymm, .eqRefl _] :
      _ ⊢[PRAAx] cutoffCell (Syn.shift p) (Syn.shift s) (Syn.shift B) (Syn.shift h) (Syn.shift S) (Syn.shift H)
          (Syn.shift a+(Syn.shift r+var 0)) (Syn.shift N) ≐
        cutoffCell (Syn.shift p) (Syn.shift s) (Syn.shift B) (Syn.shift h) (Syn.shift S) (Syn.shift H)
          ((Syn.shift a+Syn.shift r)+var 0) (Syn.shift N)).eqTrans
      (cutoff_body_at _ _ _ _ _ _ _ _ _).eqSymm)

/-- Enlarging the selected window on a fixed mesh adds exactly its two
outer blocks of original left-endpoint cells. -/
theorem cutoff_window_tail_split (p s B h S H U V N : PTm n)
    (hUV : Γ ⊢[PRAAx] le U V) (hV : Γ ⊢[PRAAx] le V (S*H)) (hU : Γ ⊢[PRAAx] le one U) :
    let r := monus V U
    Γ ⊢[PRAAx] qsub (cutoffWindow p s B h S H V N) (cutoffWindow p s B h S H U N) ≐
      qadd (negativeTail p s B h S H U N r) (positiveTail p s B h S H (pred U) N r) := by
  let a := monus (S*H) V; let b := monus (S*H) U; let r := monus V U
  let L := negativeTail p s B h S H U N r; let M := cutoffWindow p s B h S H U N
  let R := positiveTail p s B h S H (pred U) N r
  have eV : Γ ⊢[PRAAx] V ≐ U+r := eq_add_of_le hUV
  have eA : Γ ⊢[PRAAx] a+r ≐ b := by
    dsimp only [a,b,r]; ipra_lc natEq (eq_add_of_le (le_trans hUV hV)) - natEq (eq_add_of_le hV) - natEq eV
  have endA : Γ ⊢[PRAAx] (a+r)+two*U ≐ S*H+succ (pred U) := by
    refine (congrAdd eA (.eqRefl _)).eqTrans ?_
    dsimp only [b]; ipra_lc -natEq (eq_add_of_le (le_trans hUV hV)) + natEq (Common.pos_of_one_le hU)
  have split : Γ ⊢[PRAAx] cutoffWindow p s B h S H V N ≐ qadd L (qadd M R) :=
    (cutoff_range_congr p s B h S H N (.eqRefl a)
      (by ipra_lc 2*natEq eV : Γ ⊢[PRAAx] two*V ≐ r+(two*U+r))).eqTrans
      ((cutoff_range_split p s B h S H a N r (two*U+r)).eqTrans
        (qadd_congr (cutoff_range_congr p s B h S H N (congrMonus (.eqRefl _) eV) (.eqRefl r))
          ((cutoff_range_split p s B h S H (a+r) N (two*U) r).eqTrans
            (qadd_congr (cutoff_range_congr p s B h S H N eA (.eqRefl _))
              (cutoff_range_congr p s B h S H N endA (.eqRefl _))))))
  exact (qsub_congr (split.eqTrans ((qadd_congr (.eqRefl _) (GaussianReciprocalHorner.qadd_commutative M R)).eqTrans
    (qadd_associative L R M).eqSymm)) (.eqRefl M)).eqTrans
    (GaussianReciprocalHorner.qsub_add_cancel (qadd L R) M (GaussianRationalHorner.qadd_canonical _ _))

/-- Uniform quantitative truncation of the literal two-sided scalar
Perron window on its original mesh, including the boundary row. -/
theorem cutoff_window_truncation (p s B h S H U V N : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hh : Γ ⊢[PRAAx] le one h) (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] le one N) (hU : Γ ⊢[PRAAx] le two U)
    (hUV : Γ ⊢[PRAAx] le U V) (hV : Γ ⊢[PRAAx] le V (S*H)) :
    Γ ⊢[PRAAx] distanceBounded (cutoffWindow p s B h S H V N) (cutoffWindow p s B h S H U N)
      (num 27*pw B (num 3)*S) ((h*pw N two)*U) := by
  let r := monus V U
  have h₁ : Γ ⊢[PRAAx] le one U := by ipra_metric_pos
  have hp : Γ ⊢[PRAAx] le one (pred U) := Order.le_of_lt_succ (le_congr (.eqRefl two) (Common.pos_of_one_le h₁) hU)
  ipra_bound_arith with
    [cutoff_window_tail_split p s B h S H U V N hUV hV h₁,
     negative_tail_bound p s B h S H U N r hB hh hS hN h₁ (le_congr (eq_add_of_le hUV) (.eqRefl _) hV),
     (by ipra_radius_mono (positive_tail_bound p s B h S H (pred U) N r hB hh hS hN hp) with
         [(by ipra_le! with [(succ_eq_add_one (pred U)).eqSymm.eqTrans (Common.pos_of_one_le h₁).eqSymm, hp] :
           Γ ⊢[PRAAx] le U (two*pred U))] :
       Γ ⊢[PRAAx] bounded (positiveTail p s B h S H (pred U) N r) (two*(num 9*pw B (num 3)*S)) ((h*pw N two)*U))]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedRightPerronTail
