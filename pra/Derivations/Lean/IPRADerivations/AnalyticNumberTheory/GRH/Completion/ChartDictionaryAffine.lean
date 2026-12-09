import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LogDerivGermOverlap
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalPolynomialDilation
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-!
# The affine chart map from the evaluator chart to a stage chart

The L-function side stores its tables `P` in the evaluator chart: `P(w)` is a value at
`s = c_J + w`. The continuation reads its germs in the chart of the stage `t`: the chart variable
`z` sits at `s = σ_t - (u/v)·z`. A table in the stage chart is therefore the evaluator table
recentred at `c = σ_t - c_J` and dilated by `m = -(u/v)`:

  `chartTable P N c m (z) = P(c + m·z)`        (`chart_evaluation`),

built from the exact translation `GaussianRationalTranslation.translated` and the exact dilation
`GaussianRationalPolynomialDilation.dilated`, for arbitrary Gaussian rationals `c`, `m`. Proved
here, as object derivations for free terms:

* `chart_length`, `chart_canonical`: the length `N+1` and the canonical coefficients in the format
  of the continuation (`PrimeRemainderLaplaceCauchyDiskCaps.canonicalCoefficients`), with no
  hypothesis on `P`;
* `chart_disk_cap`: a cap `|P(c+w)| ≤ A/D` on the disk `|w| ≤ R/S` about the centre
  (`centreCap`) and `|m| ≤ U/V` give the cap `diskCap` of the chart table on `|z| ≤ R'/S'`
  whenever `U·R'·S ≤ R·V·S'`; for `m = -(u/v)` this is the radius `ρ·v/u` (`stage_disk_cap`);
* `centre_cap_of_disk`: a cap of `P` on a disk about the origin of the evaluator chart gives the
  cap about a centre `c` on the remaining radius;
* `chart_overlap`: the change of centre of the continuation (`FinitePolePilotTransfer.chartOverlap`:
  the next centre is the point `1/2` of the current chart). If the next centre is
  `c' = c + m/2` and two tables `P'`, `P` agree within `2^-e` on a disk about `c'` that contains
  the points `c' + m·v/8`, `|v| ≤ 1`, then their chart tables at `c'` and `c` satisfy
  `chartOverlap` with error `2^-e`. For one table (`P' = P`) the agreement is exact
  (`centre_agreement_self`);
* `stage_step`, `stage_overlap`: for `σ_t = a_t/b`, `b = w·2v`, `a_t = a_{t+1} + u·w` (the
  numerators of `ActualScheduleFamily.stageGrid`) the centres `c_t = σ_t - c_J` satisfy
  `c_{t+1} = c_t + m/2` with `m = -(u/v)`: one step `1/2` in `z` is `u/(2v)` in `s`.

Not proved here: no mathematical input is assumed. The caps (`centreCap`, `diskCap`) and the
agreement of two tables (`centreAgreement`) are hypotheses of the transport theorems, as are the
order relations displayed in each statement; producing them for the L-function tables is the
business of the evaluator side.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartDictionaryAffine

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono bounded_radius_mono_same)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (canonical evaluate qadd qmul qmul_canonical positive_product subst_qadd subst_qmul)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub subst_qnegative subst_qsub)
open GaussianRationalPowerDifference (bounded_sum_same distance_refl_zero)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_negative)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianRationalTranslation (translated translated_length translation_evaluation evaluate_congr
  subst_translated)
open GaussianRationalPolynomialDilation (dilated dilated_length dilated_lookup dilation_evaluation
  subst_dilated)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open FinitePolePilotTransfer (chartOverlap subst_chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients)
open LogDerivGermOverlap (point_identity new_point_bound eight_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The chart table -/

/-- The table `P` (degree `N`) recentred at `c` and dilated by `m`: `z ↦ P(c + m·z)`. -/
def chartTable (P N c m : PTm n) : PTm n := dilated (translated P N c) N m
ipra_subst chartTable [subst_dilated,subst_translated]

theorem chart_length (P N c m : PTm n) : Γ ⊢[PRAAx] length (chartTable P N c m) ≐ succ N :=
  dilated_length _ _ _

/-- `chartTable P N c m (z) = P(c + m·z)`. -/
theorem chart_evaluation (P N c m z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N) :
    Γ ⊢[PRAAx] evaluate (chartTable P N c m) z ≐ evaluate P (qadd c (qmul m z)) :=
  (dilation_evaluation (translated P N c) N m z (translated_length P N c)).eqTrans
    (translation_evaluation P N c (qmul m z) hP)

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

private theorem centre_point (P c R S A D Rc Rw w : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] bounded c Rc S) (fit : Γ ⊢[PRAAx] le (Rc+Rw) R)
    (cap : Γ ⊢[PRAAx] diskCap P R S A D) (hw : Γ ⊢[PRAAx] bounded w Rw S) :
    Γ ⊢[PRAAx] bounded (evaluate P (qadd c w)) A D :=
  disk_cap_at _ _ _ _ _ _ cap (bounded_radius_mono_same hS fit (bounded_sum_same c w Rc Rw S hS hc hw))

/-- A cap of `P` on the disk `|w| ≤ R/S` about the origin of the evaluator chart gives the cap on
the disk `|w| ≤ Rw/S` about a centre `c` with `|c| ≤ Rc/S`, if `Rc + Rw ≤ R`. -/
theorem centre_cap_of_disk (P c R S A D Rc Rw : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hc : Γ ⊢[PRAAx] bounded c Rc S) (fit : Γ ⊢[PRAAx] le (Rc+Rw) R)
    (cap : Γ ⊢[PRAAx] diskCap P R S A D) : Γ ⊢[PRAAx] centreCap P c Rw S A D := by
  unfold centreCap
  ipra_enter [hw] with [hS,hc,fit,cap] using [subst_diskCap]
  exact centre_point _ _ _ _ _ _ _ _ (var 0) hS hc fit cap hw

private theorem chart_cap_point (P N c m R S A D U V R' S' z : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V) (hS' : Γ ⊢[PRAAx] le one S')
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*R'*S) (R*(V*S')))
    (cap : Γ ⊢[PRAAx] centreCap P c R S A D) (hz : Γ ⊢[PRAAx] bounded z R' S') :
    Γ ⊢[PRAAx] bounded (evaluate (chartTable P N c m) z) A D := by
  have mz := bounded_product m z U V R' S' hV hS' hm hz
  have w : Γ ⊢[PRAAx] bounded (qmul m z) R S :=
    bounded_radius_mono _ _ _ _ _ (positive_product V S' hV hS') hS reach mz
  exact bound_congr (chart_evaluation P N c m z hP).eqSymm (.eqRefl _) (.eqRefl _) (centre_cap_at _ _ _ _ _ _ _ cap w)

/-- **Cap transport.** A cap `|P(c+w)| ≤ A/D` on `|w| ≤ R/S` and `|m| ≤ U/V` give the cap
`|chartTable P N c m (z)| ≤ A/D` on `|z| ≤ R'/S'` whenever `U·R'·S ≤ R·V·S'`. -/
theorem chart_disk_cap (P N c m R S A D U V R' S' : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V) (hS' : Γ ⊢[PRAAx] le one S')
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*R'*S) (R*(V*S')))
    (cap : Γ ⊢[PRAAx] centreCap P c R S A D) :
    Γ ⊢[PRAAx] diskCap (chartTable P N c m) R' S' A D := by
  unfold diskCap
  ipra_enter [hz] with [hP,hS,hV,hS',hm,reach,cap] using [subst_length,subst_chartTable,subst_centreCap]
  exact chart_cap_point _ _ _ _ _ _ _ _ _ _ _ _ (var 0) hP hS hV hS' hm reach cap hz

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
  have hb := unit_positive (Γ := (bounded (var 0) (Syn.shift R) (Syn.shift S)) :: Γ.map Fm.shift) (Syn.shift e)
  exact distance_radius_mono_same hb (zero_le one) (distance_refl_zero _ _ hb)

/-- `c + m·((4+v)/8) = (c + m/2) + m·(v/8)`. -/
theorem chart_point_shift (c m v : PTm n) :
    Γ ⊢[PRAAx] qadd c (qmul m (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) ≐
      qadd (qadd c (qmul m LogDerivGermOverlap.half)) (qmul m (qmul (radiusPoint one (num 8)) v)) := by
  have hp := point_identity (Γ := Γ) v
  have e : Γ ⊢[PRAAx] qadd c (qmul m (qadd LogDerivGermOverlap.half (qmul (radiusPoint one (num 8)) v))) ≐
      qadd (qadd c (qmul m LogDerivGermOverlap.half)) (qmul m (qmul (radiusPoint one (num 8)) v)) := by
    ipra_gauss_eq
  exact (qadd_congr (.eqRefl c) (qmul_congr (.eqRefl m) hp.eqSymm)).eqTrans e

private theorem overlap_point (P' N' P N c' c m U V R S e v : PTm n)
    (hP' : Γ ⊢[PRAAx] length P' ≐ succ N') (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 10*S) (R*(V*num 16)))
    (agree : Γ ⊢[PRAAx] centreAgreement P' P c' R S e) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (chartTable P' N' c' m) (qmul (radiusPoint one (num 8)) v))
      (evaluate (chartTable P N c m) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit e) := by
  let a := qmul (radiusPoint one (num 8)) v
  have h16 : Γ ⊢[PRAAx] le one (num 16 : PTm n) := le_of_eq_add (d := num 15) (by ipra_ring)
  have ma := bounded_product m a U V (num 10) (num 16) hV h16 hm (new_point_bound v hv)
  have w : Γ ⊢[PRAAx] bounded (qmul m a) R S :=
    bounded_radius_mono _ _ _ _ _ (positive_product V (num 16) hV h16) hS reach ma
  have new := chart_evaluation P' N' c' m a hP'
  have old := (chart_evaluation P N c m _ hP).eqTrans
    (evaluate_congr (.eqRefl P) ((chart_point_shift c m v).eqTrans (qadd_congr hstep (.eqRefl _))))
  exact distance_congr new.eqSymm old.eqSymm (.eqRefl _) (.eqRefl _) (agreement_at _ _ _ _ _ _ _ agree w)

/-- **Overlap transport.** If the next centre is `c' = c + m/2`, the tables `P'`, `P` agree within
`2^-e` on the disk `|w| ≤ R/S` about `c'`, and that disk contains `m·v/8` for `|v| ≤ 1`
(`|m|·10/16 ≤ R/S`), then the chart tables at `c'` and `c` satisfy the change of centre of the
continuation with error `2^-e`. -/
theorem chart_overlap (P' N' P N c' c m U V R S e : PTm n)
    (hP' : Γ ⊢[PRAAx] length P' ≐ succ N') (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hm : Γ ⊢[PRAAx] bounded m U V) (reach : Γ ⊢[PRAAx] le (U*num 10*S) (R*(V*num 16)))
    (agree : Γ ⊢[PRAAx] centreAgreement P' P c' R S e) :
    Γ ⊢[PRAAx] chartOverlap (chartTable P' N' c' m) (chartTable P N c m) e := by
  unfold chartOverlap
  ipra_enter [hv] with [hP',hP,hstep,hS,hV,hm,reach,agree] using [subst_length,subst_chartTable,
    subst_centreAgreement,subst_qadd,subst_qmul,LogDerivGermOverlap.subst_half,PTm.subst_num]
  exact overlap_point _ _ _ _ _ _ _ _ _ _ _ _ (var 0) hP' hP hstep hS hV hm reach agree hv

/-- The chart tables of one table at two consecutive centres overlap exactly (at every error). -/
theorem chart_overlap_self (P N c' c m U V R S e : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul m LogDerivGermOverlap.half) ≐ c')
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
    Γ ⊢[PRAAx] qadd (stageCentre a (w*(two*v)) cJ) (qmul (stageScale u v) LogDerivGermOverlap.half) ≐
      stageCentre a' (w*(two*v)) cJ := by
  have hb : Γ ⊢[PRAAx] le one (w*(two*v)) := positive_product _ _ hw (positive_product _ _ Common.one_le_two hv)
  ipra_gauss_eq with [hw, hv, hb, ha] using [stageCentre, stageScale, LogDerivGermOverlap.half, radiusPoint,
    GaussianDominantPairAlgebra.radiusNumerator]

/-- The cap transport for a stage chart: a cap on `|w| ≤ R/S` about the stage centre gives the cap
on `|z| ≤ (R·v)/(S·u)`. -/
theorem stage_disk_cap (P N a b cJ u v R S A D : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ N)
    (hu : Γ ⊢[PRAAx] le one u) (hv : Γ ⊢[PRAAx] le one v) (hS : Γ ⊢[PRAAx] le one S)
    (cap : Γ ⊢[PRAAx] centreCap P (stageCentre a b cJ) R S A D) :
    Γ ⊢[PRAAx] diskCap (stageTable P N a b cJ u v) (R*v) (S*u) A D :=
  chart_disk_cap P N _ _ R S A D u v (R*v) (S*u) hP hS hv (positive_product _ _ hS hu)
    (stage_scale_bound u v hv) (le_of_eq_add (d := zero) (by ipra_ring)) cap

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

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.ChartDictionaryAffine
