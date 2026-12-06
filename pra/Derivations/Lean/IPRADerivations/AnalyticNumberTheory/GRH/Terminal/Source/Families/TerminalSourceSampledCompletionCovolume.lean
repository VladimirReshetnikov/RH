import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceMixedCompletionCovolume
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortCovolume
import IPRADerivations.Analysis.Exponential.Estimates.GaussianRationalExponentialTangent
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower

/-! # The completed covolume at actual exponential samples

Raise each original sampled column cap by its allowed observation
error. The mixed rational Hadamard row retains both counts and its
actual determinant, and a finite product estimate pays the two
exponential stage approximations.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceSampledCompletionCovolume

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedIntegerExponentialStages (expF point majorant)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_den)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameEquivalence (cross_refl cross_symm cross_trans)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at scalar_coordinate_distance)
open GaussianPositiveRealArithmetic (sign)
open GaussianRadiusExponentialName (input)
open GaussianRationalHorner (canonical qzero qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalReciprocal (power power_canonical bound_congr)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianSignedNameExponentialOrder (realSamples)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalGaussianEmbedding (embed embed_congr subst_embed scalarZero)
open RationalValueBounds (upper upper_congr upper_two_errors_same upper_of_radius upper_order_left)
open TerminalRowWeightedGram (weightedGram)
open GaussianScalarDeterminant (scalarDet)
open TerminalSourceMixedCompletionCovolume (cohortNormCaps source_completion_mixed_covolume)
open TerminalSourceShortCovolume (real_unit_exponential)
open TerminalSourceShortNorm (stackedRows sourceShortNorm subst_sourceShortNorm source_short_norm_at)
open TerminalWeightedGramNamedCovolume (singleData subst_singleData order_of_upper_fraction diagonal_constant_at
  capAt raisedCap raisedCapWith raised_power volumeBudget)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "unitWeight" => (one : PTm 2)

def namedCohortCaps (f g : PR 2) (F X c b N k r R y S z : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift k) ⟶
    ((lt (var 0) (Syn.shift r) ⟶ realOrder constantF (expF f)
      (embed (sourceShortNorm (Syn.shift F) (Syn.shift X) (Syn.shift c) (Syn.shift b)
        (Syn.shift N) (Syn.shift k) (var 0))) (singleData (Syn.shift r) (Syn.shift R) (Syn.shift y))) ⋏
     (le (Syn.shift r) (var 0) ⟶ realOrder constantF (expF g)
      (embed (sourceShortNorm (Syn.shift F) (Syn.shift X) (Syn.shift c) (Syn.shift b)
        (Syn.shift N) (Syn.shift k) (var 0))) (singleData (monus (Syn.shift k) (Syn.shift r)) (Syn.shift S) (Syn.shift z)))))

ipra_subst namedCohortCaps [subst_lt, subst_le, GaussianNamedPositiveExponentialOrder.subst_realOrder,
  subst_embed, subst_sourceShortNorm, subst_singleData, PTm.subst_monus, Syn.subst_shift, Syn.shift_subst]

private theorem named_cohort_at (f g : PR 2) (F X c b N k r R y S z i : PTm n)
    (h : Γ ⊢[PRAAx] namedCohortCaps f g F X c b N k r R y S z) (hi : Γ ⊢[PRAAx] lt i k) :
    let v := embed (sourceShortNorm F X c b N k i)
    Γ ⊢[PRAAx] (lt i r ⟶ realOrder constantF (expF f) v (singleData r R y)) ⋏
      (le r i ⟶ realOrder constantF (expF g) v (singleData (monus k r) S z)) := by
  intro v
  have rule : Γ ⊢[PRAAx] lt i k ⟶
      ((lt i r ⟶ realOrder constantF (expF f) v (singleData r R y)) ⋏
       (le r i ⟶ realOrder constantF (expF g) v (singleData (monus k r) S z))) := by
    ipra_simpa_inst [namedCohortCaps, v, Fm.subst_imp, Fm.subst_and, subst_lt, subst_le,
      GaussianNamedPositiveExponentialOrder.subst_realOrder, subst_embed, subst_sourceShortNorm,
      subst_singleData, PTm.subst_monus] using h.allE i
  exact rule.impE hi

private theorem source_constant_read (F X c b N k i p : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] fstT (ap2 constantF p (embed (sourceShortNorm F X c b N k i))) ≐ sourceShortNorm F X c b N k i := by
  let D := TerminalRowGramDiagonal.diagonalValue unitWeight (stackedRows F X c b N k) (b*c) zero i
  have e : Γ ⊢[PRAAx] sourceShortNorm F X c b N k i ≐ D := source_short_norm_at F X c b N k i hb hi
  exact (congrFst (congrAp2 constantF (.eqRefl p) (embed_congr e))).eqTrans
    ((diagonal_constant_at unitWeight p (stackedRows F X c b N k) (b*c) zero i).eqTrans e.eqSymm)

private theorem raised_caps (f g : PR 2) (p F X c b N k r R y S z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] namedCohortCaps f g F X c b N k r R y S z) :
    Γ ⊢[PRAAx] cohortNormCaps F X c b N k r (raisedCap f p r R y) (raisedCap g p (monus k r) S z) := by
  refine .allI (.impI ?_)
  let sh (v : PTm n) := Syn.shift v
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh k) :: Γ.map Fm.shift
  let d := sourceShortNorm (sh F) (sh X) (sh c) (sh b) (sh N) (sh k) i
  have shiftCaps : Δ ⊢[PRAAx] namedCohortCaps f g (sh F) (sh X) (sh c) (sh b) (sh N) (sh k) (sh r)
      (sh R) (sh y) (sh S) (sh z) := by
    simpa only [Δ, i, sh, Syn.shift, Fm.shift, subst_namedCohortCaps] using h.shift.wk (ψ := lt i (sh k))
  have row := named_cohort_at f g _ _ _ _ _ _ _ _ _ _ _ i shiftCaps Prf.hyp0
  have read : Δ ⊢[PRAAx] fstT (ap2 constantF (sh p) (embed d)) ≐ d :=
    source_constant_read _ _ _ _ _ _ i (sh p) (Order.shift_one_le hb).wk Prf.hyp0
  have lift (j : PR 2) (q v w : PTm (n+1)) (φ : Fm PTm (n+1))
      (o : φ :: Δ ⊢[PRAAx] realOrder constantF (expF j) (embed d) (singleData q v w)) :
      φ :: Δ ⊢[PRAAx] rationalLE d (raisedCap j (sh p) q v w) :=
    order_of_upper_fraction _ _ _ _ (unit_positive (sh p))
      (upper_two_errors_same (unit_positive (sh p))
        (upper_congr read.wk (.eqRefl _) (.eqRefl _) (.eqRefl _) (real_order_at _ _ _ _ (sh p) (sh p) o)))
  have short := (Prf.impI (lift f (sh r) (sh R) (sh y) (lt i (sh r)) (row.andE₁.wk.impE Prf.hyp0)))
  have aux := (Prf.impI (lift g (monus (sh k) (sh r)) (sh S) (sh z) (le (sh r) i) (row.andE₂.wk.impE Prf.hyp0)))
  simpa only [Δ, d, i, sh, Syn.shift, raisedCap, raisedCapWith, capAt, RationalArithmetic.subst_add,
    subst_ap2, subst_fstT, subst_singleData, GaussianEuclideanDistanceName.subst_fraction,
    GaussianCoefficientNameBounds.subst_unit, PTm.subst_monus, PTm.subst_succ, PTm.subst_zero]
    using Prf.andI short aux

private theorem raised_sign (f : PR 2) (p r R y : PTm n)
    (hf : Γ ⊢[PRAAx] input f R y) (hr : Γ ⊢[PRAAx] realSamples f y) :
    Γ ⊢[PRAAx] sign (raisedCap f p r R y) := by
  let D := @GaussianRadiusExponentialName.data n
  let e := GaussianRadiusExponentialName.nameF f
  let s := singleData r R y
  let U := GaussianNameBounds.U f y
  have natural := GaussianGammaFiniteApproximantName.exponential_input f y hf.andE₁
  have radiusEq := GaussianExponentialRadiusIndependence.same_input_cross f U R y natural hf
  have stageEq := GaussianBoundedIntegerExponentialSample.one_cross f (succ r) R y hf (Common.one_le_succ r)
  have change := cross_trans _ _ _ _ _ _ radiusEq (cross_symm _ _ _ _ stageEq)
  have order : Γ ⊢[PRAAx] realOrder constantF (expF f) qzero s :=
    GaussianNamedRealOrderTransport.transport constantF constantF e (expF f) qzero qzero (D U y) s
      (cross_refl _ _ (constant_regular _)) change (GaussianRationalExponentialTangent.exponential_nonnegative f y hf.andE₁ hr)
  have zeroRead := (congrFst (constant_at (Γ := Γ) p qzero)).eqTrans RationalGaussianRealPart.real_zero
  have h := order_of_upper_fraction _ _ _ _ (unit_positive p)
    (upper_two_errors_same (unit_positive p)
      (upper_congr zeroRead (.eqRefl _) (.eqRefl _) (.eqRefl _) (real_order_at _ _ _ _ p p order)))
  exact GaussianRationalL1.nonnegative_of_lower scalarZero _ (GaussianRationalL1.nonnegative_of_representation
    _ zero one (le_refl one) (RationalGaussianEmbedding.scalar_zero_represents one)) h

def sampleBudget (r m R S : PTm n) : PTm n :=
  (majorant (succ m) S+volumeBudget m S two)*volumeBudget r R two+majorant (succ r) R*volumeBudget m S two

ipra_subst sampleBudget [GaussianBoundedIntegerExponentialStages.subst_majorant,
  TerminalWeightedGramNamedCovolume.subst_volumeBudget, PTm.subst_succ, PTm.subst_zero]

private theorem approx_bound (u v A C p : PTm n)
    (hu : Γ ⊢[PRAAx] canonical u) (hv : Γ ⊢[PRAAx] bounded v C one)
    (h : Γ ⊢[PRAAx] distanceBounded u v A (unit p)) : Γ ⊢[PRAAx] bounded u (C+A) one := by
  have err := bounded_radius_mono_den (le_refl one) (unit_positive p) h
  have sum := GaussianRationalPowerDifference.bounded_sum_one hv err
  exact bound_congr (GaussianRationalLinearProduct.add_sub_right v u hu) (.eqRefl _) (.eqRefl _) sum

private theorem mixed_sample_distance (f g : PR 2) (p r m R y S z : PTm n)
    (hf : Γ ⊢[PRAAx] input f R y) (hg : Γ ⊢[PRAAx] input g S z)
    (fr : Γ ⊢[PRAAx] realSamples f y) (gr : Γ ⊢[PRAAx] realSamples g z) :
    Γ ⊢[PRAAx] distanceBounded (qmul (power (embed (raisedCap f p r R y)) r) (power (embed (raisedCap g p m S z)) m))
      (qmul (point f p (succ r) r R y) (point g p (succ m) m S z)) (sampleBudget r m R S) (unit p) := by
  let a := power (embed (raisedCap f p r R y)) r
  let b := power (embed (raisedCap g p m S z)) m
  let A := point f p (succ r) r R y
  let B := point g p (succ m) m S z
  have pr := raised_power f p r R y two hf (real_unit_exponential f r R y fr)
  have pm := raised_power g p m S z two hg (real_unit_exponential g m S z gr)
  have boundA := GaussianBoundedIntegerExponentialSample.point_bound f p (succ r) r R y hf (le_succ_self r)
  have boundB := GaussianBoundedIntegerExponentialSample.point_bound g p (succ m) m S z hg (le_succ_self m)
  have boundb := approx_bound b B _ _ p (power_canonical _ _) boundB pm
  have first := GaussianRationalRoundedPower.distance_mul_left_one (unit_positive p) boundb pr
  have second := GaussianRationalRoundedPower.distance_mul_left_one (unit_positive p) boundA pm
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive p)
    (distance_congr (GaussianRationalPowerAlgebra.qmul_commutative b a) (GaussianRationalPowerAlgebra.qmul_commutative b A)
      (.eqRefl _) (.eqRefl _) first) second

/-- At each actual query, compare the full completed determinant to the
two literal stage observations. Both column cap errors are paid. -/
theorem sampled_completion_covolume (f g : PR 2) (p F X c b N k r R y S z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hc : Γ ⊢[PRAAx] le one c) (hr : Γ ⊢[PRAAx] le r k)
    (hf : Γ ⊢[PRAAx] input f R y) (hg : Γ ⊢[PRAAx] input g S z)
    (fr : Γ ⊢[PRAAx] realSamples f y) (gr : Γ ⊢[PRAAx] realSamples g z)
    (rows : Γ ⊢[PRAAx] namedCohortCaps f g F X c b N k r R y S z) :
    let m := monus k r
    let d := scalarDet (weightedGram unitWeight (stackedRows F X c b N k) (b*c) k zero) k
    Γ ⊢[PRAAx] upper (fstT d) (fstT (qmul (point f p (succ r) r R y) (point g p (succ m) m S z)))
      (sampleBudget r m R S) (unit p) := by
  intro m d
  let L := raisedCap f p r R y
  let M := raisedCap g p m S z
  let l := RationalScalarPowerGaussianEmbedding.power L r
  let v := RationalScalarPowerGaussianEmbedding.power M m
  have hats := raised_caps f g p F X c b N k r R y S z hb rows
  have gram := source_completion_mixed_covolume F X c b N k r L M hb hc hr
    (raised_sign f p r R y hf fr) (raised_sign g p m S z hg gr) hats
  have e := (RationalGaussianEmbedding.embed_multiply (Γ := Γ) l v).eqTrans
    (GaussianRationalSyntheticDivision.qmul_congr (RationalScalarPowerGaussianEmbedding.power_embedding L r)
      (RationalScalarPowerGaussianEmbedding.power_embedding M m))
  have read := ((congrFst e).eqSymm.eqTrans (fst_pair _ _)).eqTrans
    (RationalNormalForm.normalize_fixed_point _ (RationalArithmetic.multiply_guard l v))
  have first : Γ ⊢[PRAAx] rationalLE (fstT d) (fstT (qmul (power (embed L) r) (power (embed M) m))) :=
    rationalLE_congr (.eqRefl _) read.eqSymm gram.andE₂.andE₂
  have near := scalar_coordinate_distance _ _ _ _ (unit_positive p)
    (mixed_sample_distance f g p r m R y S z hf hg fr gr)
  exact upper_order_left _ _ _ _ _ first (upper_of_radius _ _ _ _ near)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSourceSampledCompletionCovolume
