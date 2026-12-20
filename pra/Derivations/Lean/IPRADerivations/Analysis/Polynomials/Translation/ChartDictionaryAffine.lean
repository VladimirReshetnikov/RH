import IPRADerivations.Analysis.Polynomials.Translation.GaussianAffinePolynomial
import IPRADerivations.Analysis.Polynomials.Translation.ChartOverlap
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# Affine changes of variable in polynomial tables

The substitution `z ↦ c + m·z` sends a polynomial `P` to the table of `P(c + m·z)`.
This file transports bounds on disks about arbitrary centres and estimates the
agreement of two tables whose centres differ by half a step.

The table has the prescribed length and canonical coefficients. A bound
`|P(c+w)| ≤ A/D` on `|w| ≤ R/S` applies at `w = m·z` whenever the scaled disk
fits inside that radius. The corresponding comparison of the two tables uses
`c′ = c + m/2` and `|v| ≤ 1` to compare the arguments `v/8` and `(4+v)/8`.
The final lemmas specialize to centres `a/b - c_J` and scale `-(u/v)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.ChartDictionaryAffine

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalHorner (evaluate qadd qmul qmul_canonical subst_qadd subst_qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub subst_qnegative subst_qsub)
open GaussianRationalReciprocal (bounded_negative)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRationalPolynomialDilation (dilated_lookup)
open GaussianPolynomialDisk (diskCap disk_cap_at subst_diskCap canonicalCoefficients)
open ChartOverlap (chartOverlap point_identity new_point_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The chart table -/

export GaussianAffinePolynomial (chartTable subst_chartTable chart_length chart_evaluation)

/-- The coefficients of the chart table are canonical, in the format of the continuation. -/
theorem chart_canonical (P N c m d J : PTm n) (hN : Γ ⊢[PRAAx] N ≐ d) :
    Γ ⊢[PRAAx] canonicalCoefficients (chartTable P N c m) d J := by
  unfold canonicalCoefficients
  ipra_enter [_hin] with [hN] using [subst_chartTable]
  exact GaussianRationalHorner.canonical_congr
    (dilated_lookup _ _ _ _ (le_congr (.eqRefl _) hN.eqSymm (Common.monus_le_self _ _))) (qmul_canonical _ _)

/-! ### Caps -/

/-- `|P(c + w)| ≤ A/D` for every `w` with `|w| ≤ R/S`: a cap of `P` on the disk of radius `R/S`
about `c`. -/
def centreCap (P c R S A D : PTm n) : Fm PTm n := .all
  (bounded (var 0) (Syn.shift R) (Syn.shift S) ⟶
    bounded (evaluate (Syn.shift P) (qadd (Syn.shift c) (var 0))) (Syn.shift A) (Syn.shift D))
ipra_subst centreCap [Syn.shift_subst,Syn.subst_shift]

theorem centre_cap_at (P c R S A D w : PTm n) (h : Γ ⊢[PRAAx] centreCap P c R S A D)
    (hw : Γ ⊢[PRAAx] bounded w R S) : Γ ⊢[PRAAx] bounded (evaluate P (qadd c w)) A D := by
  ipra_elim h at w with [hw] using [centreCap]

/-- A cap of `P` on the disk `|w| ≤ R/S` about the origin of the evaluator chart gives the cap on
the disk `|w| ≤ Rw/S` about a centre `c` with `|c| ≤ Rc/S`, if `Rc + Rw ≤ R`. -/
theorem centre_cap_of_disk (P c R S A D Rc Rw : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] bounded c Rc S) (fit : Γ ⊢[PRAAx] le (Rc+Rw) R)
    (cap : Γ ⊢[PRAAx] diskCap P R S A D) : Γ ⊢[PRAAx] centreCap P c Rw S A D := by
  unfold centreCap
  ipra_enter [hw] with [hS,hc,fit,cap] using [subst_diskCap]
  exact disk_cap_at _ _ _ _ _ _ cap (by ipra_bound_arith)

/-- **Cap transport.** A cap `|P(c+w)| ≤ A/D` on `|w| ≤ R/S` and `|m| ≤ U/V` give the cap
`|chartTable P N c m (z)| ≤ A/D` on `|z| ≤ R'/S'` whenever `U·R'·S ≤ R·V·S'`. -/
theorem chart_disk_cap (P N c m R S A D U V R' S' : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V) (hS' : Γ ⊢[PRAAx] le one S')
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*R'*S) (R*(V*S')))
    (cap : Γ ⊢[PRAAx] centreCap P c R S A D) :
    Γ ⊢[PRAAx] diskCap (chartTable P N c m) R' S' A D := by
  unfold diskCap
  ipra_enter [hz] with [hP,hS,hV,hS',hm,reach,cap] using [subst_length,subst_chartTable,subst_centreCap]
  refine GaussianRationalReciprocal.bound_congr (chart_evaluation _ _ _ _ (var 0) hP).eqSymm (.eqRefl _) (.eqRefl _)
    (centre_cap_at _ _ _ _ _ _ _ cap ?_)
  ipra_bound_arith

/-! ### Change of centre -/

/-- `|P'(c + w) - P(c + w)| ≤ 2^-e` for every `w` with `|w| ≤ R/S`: two tables agree on the disk of
radius `R/S` about `c`. -/
def centreAgreement (P' P c R S e : PTm n) : Fm PTm n := .all
  (bounded (var 0) (Syn.shift R) (Syn.shift S) ⟶
    distanceBounded (evaluate (Syn.shift P') (qadd (Syn.shift c) (var 0)))
      (evaluate (Syn.shift P) (qadd (Syn.shift c) (var 0))) one (unit (Syn.shift e)))
ipra_subst centreAgreement [Syn.shift_subst,Syn.subst_shift]

theorem agreement_at (P' P c R S e w : PTm n) (h : Γ ⊢[PRAAx] centreAgreement P' P c R S e)
    (hw : Γ ⊢[PRAAx] bounded w R S) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P' (qadd c w)) (evaluate P (qadd c w)) one (unit e) := by
  ipra_elim h at w with [hw] using [centreAgreement]

/-- One table agrees with itself exactly. -/
theorem centre_agreement_self (P c R S e : PTm n) : Γ ⊢[PRAAx] centreAgreement P P c R S e := by
  unfold centreAgreement
  ipra_enter [_hw]
  ipra_metric_chain []

/-- `c + m·((4+v)/8) = (c + m/2) + m·(v/8)`. -/
theorem chart_point_shift (c m v : PTm n) :
    Γ ⊢[PRAAx] qadd c (qmul m (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) ≐
      qadd (qadd c (qmul m ChartOverlap.half)) (qmul m (qmul (radiusPoint one (num 8)) v)) := by
  ipra_rw [← point_identity v]
  ipra_gauss_eq

/-- **Overlap transport.** If the next centre is `c' = c + m/2`, the tables `P'`, `P` agree within
`2^-e` on the disk `|w| ≤ R/S` about `c'`, and that disk contains `m·v/8` for `|v| ≤ 1`
(`|m|·10/16 ≤ R/S`), then the chart tables at `c'` and `c` satisfy the change of centre of the
continuation with error `2^-e`. -/
theorem chart_overlap (P' N' P N c' c m U V R S e : PTm n)
    (hP' : Γ ⊢[PRAAx] length P' ≐ succ N') (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m ChartOverlap.half) ≐ c')
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 10*S) (R*(V*num 16)))
    (agree : Γ ⊢[PRAAx] centreAgreement P' P c' R S e) :
    Γ ⊢[PRAAx] chartOverlap (chartTable P' N' c' m) (chartTable P N c m) e := by
  unfold chartOverlap
  ipra_enter [hv] with [hP',hP,hstep,hS,hV,hm,reach,agree] using [subst_length,subst_chartTable,
    subst_centreAgreement,subst_qadd,subst_qmul,ChartOverlap.subst_half,PTm.subst_num]
  refine GaussianRationalDistanceOrder.distance_congr (chart_evaluation _ _ _ _ _ hP').eqSymm
    ((chart_evaluation _ _ _ _ _ hP).eqTrans (evaluate_congr (.eqRefl _)
      ((chart_point_shift _ _ (var 0)).eqTrans
        (GaussianRationalSyntheticDivision.qadd_congr hstep (.eqRefl _))))).eqSymm
    (.eqRefl _) (.eqRefl _) (agreement_at _ _ _ _ _ _ _ agree ?_)
  ipra_bound_arith with [new_point_bound (var 0) hv]

/-- The chart tables of one table at two consecutive centres overlap exactly (at every error). -/
theorem chart_overlap_self (P N c' c m U V R S e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m ChartOverlap.half) ≐ c')
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 10*S) (R*(V*num 16))) :
    Γ ⊢[PRAAx] chartOverlap (chartTable P N c' m) (chartTable P N c m) e :=
  chart_overlap P N P N c' c m U V R S e hP hP hstep hS hV hm reach (centre_agreement_self P c' R S e)

/-! ### The stage charts -/

/-- The centre `a/b - c_J` of a stage chart in the evaluator chart. -/
def stageCentre (a b cJ : PTm n) : PTm n := qsub (radiusPoint a b) (radiusPoint cJ one)
/-- The dilation `-(u/v)` of the stage charts. -/
def stageScale (u v : PTm n) : PTm n := qnegative (radiusPoint u v)
ipra_subst stageCentre [subst_qsub,subst_radiusPoint]
ipra_subst stageScale [subst_qnegative,subst_radiusPoint]

/-- The table `P` of the evaluator chart in the chart of the stage with exponent `σ = a/b`:
`z ↦ P(a/b - c_J - (u/v)·z)`. -/
def stageTable (P N a b cJ u v : PTm n) : PTm n := chartTable P N (stageCentre a b cJ) (stageScale u v)
ipra_subst stageTable [subst_chartTable,subst_stageCentre,subst_stageScale]

theorem stage_scale_bound (u v : PTm n) (hv : Γ ⊢[PRAAx] le one v) :
    Γ ⊢[PRAAx] bounded (stageScale u v) u v :=
  bounded_negative _ _ _ hv (radius_bounded u v hv)

/-- `stageTable P N a b cJ u v (z) = P(a/b - c_J - (u/v)·z)`. -/
theorem stage_evaluation (P N a b cJ u v z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N) :
    Γ ⊢[PRAAx] evaluate (stageTable P N a b cJ u v) z ≐
      evaluate P (qadd (stageCentre a b cJ) (qmul (stageScale u v) z)) :=
  chart_evaluation P N _ _ z hP

/-- **One stage step.** With `b = w·2v` and `a = a' + u·w`, the centre `a/b - c_J` moved by
`-(u/v)·(1/2)` is the centre `a'/b - c_J`: one step `1/2` in `z` is `u/(2v)` in `s`. -/
theorem stage_step (a a' u v w cJ : PTm n) (hw : Γ ⊢[PRAAx] le one w) (hv : Γ ⊢[PRAAx] le one v)
    (ha : Γ ⊢[PRAAx] a ≐ a'+u*w) :
    Γ ⊢[PRAAx] qadd (stageCentre a (w*(two*v)) cJ) (qmul (stageScale u v) ChartOverlap.half) ≐
      stageCentre a' (w*(two*v)) cJ := by
  ipra_gauss_eq with [hw, hv, (by ipra_metric_pos : Γ ⊢[PRAAx] le one (w*(two*v))), ha]
    using [stageCentre, stageScale, ChartOverlap.half, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-- The cap transport for a stage chart: a cap on `|w| ≤ R/S` about the stage centre gives the cap
on `|z| ≤ (R·v)/(S·u)`. -/
theorem stage_disk_cap (P N a b cJ u v R S A D : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v) (hS : Γ ⊢[PRAAx] le one S)
    (cap : Γ ⊢[PRAAx] centreCap P (stageCentre a b cJ) R S A D) :
    Γ ⊢[PRAAx] diskCap (stageTable P N a b cJ u v) (R*v) (S*u) A D :=
  chart_disk_cap P N _ _ R S A D u v (R*v) (S*u) hP hS hv (by ipra_metric_pos)
    (stage_scale_bound u v hv) (by ipra_le!) cap

/-- **The stage overlap.** With `b = w·2v` and `a = a' + u·w`, tables `P'`, `P` that agree within
`2^-e` on the disk `|w| ≤ R/S` about the next stage centre `a'/b - c_J`, with
`(u/v)·(10/16) ≤ R/S`, give the change of centre of the continuation between the stage charts. -/
theorem stage_overlap (P' N' P N a a' u v w cJ R S e : PTm n)
    (hP' : Γ ⊢[PRAAx] length P' ≐ succ N') (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hw : Γ ⊢[PRAAx] le one w) (hv : Γ ⊢[PRAAx] le one v) (hS : Γ ⊢[PRAAx] le one S)
    (ha : Γ ⊢[PRAAx] a ≐ a'+u*w)
    (reach : Γ ⊢[PRAAx] le (u*num 10*S) (R*(v*num 16)))
    (agree : Γ ⊢[PRAAx] centreAgreement P' P (stageCentre a' (w*(two*v)) cJ) R S e) :
    Γ ⊢[PRAAx] chartOverlap (stageTable P' N' a' (w*(two*v)) cJ u v) (stageTable P N a (w*(two*v)) cJ u v) e :=
  chart_overlap P' N' P N _ _ _ u v R S e hP' hP (stage_step a a' u v w cJ hw hv ha) hS hv
    (stage_scale_bound u v hv) reach agree

#print axioms chart_evaluation
#print axioms chart_canonical
#print axioms chart_disk_cap
#print axioms chart_overlap
#print axioms stage_step
#print axioms stage_overlap

end LeanProofs.IPRA.Analysis.ChartDictionaryAffine
