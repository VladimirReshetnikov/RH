import IPRADerivations.AnalyticNumberTheory.GRH.Completion.BoxRightmostApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ModelJoinPath

/-!
# The separations along the stage path of the continuation from the gaps at its last centre

The centre of the stage `t` of the continuation in the chart of the rational model is
`c(t,x) = σ_t + r0`, `σ_t = a_t/b`, `a_t = j_k·2v′ ∸ t·u·w`, `b = w·2v′`
(`ModelJoinPath.joinCentre`). The path is real and runs to the left:

* `join_centre_height`: `im c(t,x) = im r0` (as rational values);
* `join_centre_order`: `t ≤ T` gives `re c(T,x) ≤ re c(t,x)` (the truncated subtraction in `a_t`
  only helps: no room hypothesis is needed).

So the box is taken about the height of `y = r0` (`BoxRightmostSearch.inBox (r0) r H S`:
`|im (r0 − r)| ≤ H/S`), and the gaps are asked at the LAST centre `c(T,x)` only:

* `join_stage_apart`: for `t ≤ T`, `AgreementChainModel.centreApart rb Ru Rt c(t,x) e F` from
  the gap of `c(T,x)` from the rightmost root of `Ru` in the box, from an abscissa `b` with no
  root of `Rt` in the box to its right, and from the pole `rb`.
* `joinRestBody`, `joinRestInputs`: the hypotheses of `ModelJoinPath.joinStageBody`,
  `joinPathInputs` other than the two separations (the cap of the polynomial part, the cap
  program and the two degree conditions).
* `join_path_of_gaps`: `ModelJoinPath.joinPathInputs` (the hypothesis `path` of
  `ModelJoinTop.model_join_contradiction_path`) from the three gaps at `c(T,x)` and
  `joinRestInputs`.

Hypotheses: `1 ≤ w`, `1 ≤ v′`, `1 ≤ F`, `1 ≤ S`, `length Ru ≤ Ku + 1`, `e·S ≤ F·H`, the three
gaps at the last centre (`BoxRightmostGap.gapAbove`), `BoxRightmostApart.boxLeftOf` for the
twisted list, and `joinRestInputs`. None of them is proved here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostPath

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (horizon)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open RationalArgmin (rationalLE rationalEq rationalLE_congr rationalEq_congr)
open GaussianCoefficientNameBounds (unit)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianRationalHorner (qadd positive_product)
open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticBounds (add_monotone)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ActualScheduleClock (degreeProgram)
open ActualScheduleFamily (kernel_numerator_at)
open ChartDictionaryAffine (centreCap stageCentre)
open ChartDictionaryStages (familyNumerator familyDenominator)
open WeightedContourTables (polyTable)
open AgreementChainModel (centreApart modelCap modelRadius)
open ModelJoinPath (joinCentre join_centre_at joinStageBody joinPathInputs)
open BoxRightmostGap (gapAbove real_difference imaginary_difference eq_of_representations
  rational_eq_trans rational_eq_of_eq)
open BoxRightmostSearch (boxRightmost)
open BoxRightmostApart (boxLeftOf centre_apart_of_gaps)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-! ## The real and the imaginary part of a stage centre -/

/-- Truncated subtraction is antitone in the subtrahend. -/
theorem monus_antitone (M p q : PTm n) (h : Γ ⊢[PRAAx] le p q) :
    Γ ⊢[PRAAx] le (monus M q) (monus M p) :=
  .orE (le_total q M)
    (by
      have e := natEq (eq_add_of_le (Prf.hyp0 : (le q M :: Γ) ⊢[PRAAx] le q M))
      have m := Common.le_add_monus (Γ := le q M :: Γ) M p
      have h' := h.wk (ψ := le q M)
      ipra_le sl m + sl h' with e)
    (le_congr (Prf.hyp0 : (le M q :: Γ) ⊢[PRAAx] monus M q ≐ zero).eqSymm (.eqRefl _)
      (zero_le _))

/-- `a′ ≤ a` gives `a′/b ≤ a/b`. -/
theorem radius_real_order (a a' b : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] le a' a) :
    Γ ⊢[PRAAx] rationalLE (fstT (radiusPoint a' b)) (fstT (radiusPoint a b)) := by
  refine RationalArithmetic.order_of_representations _ _ _ _ b b
    (radius_represents a' b hb).andE₁ (radius_represents a b hb).andE₁ hb hb
    (zle_of_toZ (monus a a' * b) ?_)
  have e := natEq (eq_add_of_le h)
  simp only [radiusNumerator, ComplexLogarithmRemainder.eval_re_code, ZT.toZ_mul, ZT.toZ_ofNat]
  ipra_simps
  linear_combination -(𝔞 b) * e

/-- The real part of `a/b − 0 + r`. -/
theorem centre_real (a b r : PTm n) :
    Γ ⊢[PRAAx] fstT (qadd (stageCentre a b zero) r) ≐
      RationalArithmetic.add (RationalArithmetic.add (fstT (radiusPoint a b))
        (RationalArithmetic.negative (fstT (radiusPoint zero one)))) (fstT r) :=
  (fst_pair _ _).eqTrans (RationalAlgebra.add_congr
    (real_difference (radiusPoint a b) (radiusPoint zero one)) (.eqRefl (fstT r)))

/-- The imaginary part of `a/b − 0 + r`. -/
theorem centre_imaginary (a b r : PTm n) :
    Γ ⊢[PRAAx] sndT (qadd (stageCentre a b zero) r) ≐
      RationalArithmetic.add (RationalArithmetic.add (sndT (radiusPoint a b))
        (RationalArithmetic.negative (sndT (radiusPoint zero one)))) (sndT r) :=
  (snd_pair _ _).eqTrans (RationalAlgebra.add_congr
    (imaginary_difference (radiusPoint a b) (radiusPoint zero one)) (.eqRefl (sndT r)))

/-- `a′ ≤ a` gives `re (a′/b + r) ≤ re (a/b + r)`. -/
theorem centre_order (a a' b r : PTm n) (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] le a' a) :
    Γ ⊢[PRAAx] rationalLE (fstT (qadd (stageCentre a' b zero) r))
      (fstT (qadd (stageCentre a b zero) r)) :=
  rationalLE_congr (centre_real a' b r).eqSymm (centre_real a b r).eqSymm
    (add_monotone _ _ _ _
      (add_monotone _ _ _ _ (radius_real_order a a' b hb h) (RationalArgmin.reflexive _))
      (RationalArgmin.reflexive _))

/-- `im (a/b + r) = im r`. -/
theorem centre_height (a b r : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] rationalEq (sndT (qadd (stageCentre a b zero) r)) (sndT r) := by
  have rep := RationalRepresentations.represents_add _ (sndT r) _ _ _ _
    (RationalRepresentations.represents_add (sndT (radiusPoint a b))
      (RationalArithmetic.negative (sndT (radiusPoint zero one))) _ _ _ _
      (radius_represents (Γ := Γ) a b hb).andE₂
      (RationalRepresentations.represents_negative _ _ _
        (radius_represents (Γ := Γ) zero one (le_refl one)).andE₂))
    (RationalRepresentations.represents_self (sndT r))
  refine rational_eq_trans (rational_eq_of_eq (centre_imaginary a b r))
    (eq_of_representations _ (sndT r) _ _ _ _ rep (RationalRepresentations.represents_self (sndT r))
      (positive_product _ _ (positive_product _ _ hb (le_refl one))
        (RationalArgmin.denominator_positive _))
      (RationalArgmin.denominator_positive _) ?_)
  simp only [radiusNumerator, ComplexLogarithmRemainder.eval_im_code, ZT.toZ_mul, ZT.toZ_add,
    ZT.toZ_neg, ZT.toZ_ofNat]
  ipra_simps
  ring

/-- The numerators of the stage exponents decrease. -/
theorem family_numerator_antitone (g : Grid) (t T x : PTm n) (h : Γ ⊢[PRAAx] le t T) :
    Γ ⊢[PRAAx] le (familyNumerator g T x) (familyNumerator g t x) :=
  le_congr (kernel_numerator_at g T x).eqSymm (kernel_numerator_at g t x).eqSymm
    (monus_antitone _ _ _ (mul_le_mul_right _ h))

theorem family_denominator_positive (g : Grid) (x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] le one (familyDenominator g x) :=
  positive_product _ _ hw (positive_product _ _ Common.one_le_two hv)

/-- **The path is at the height of `r0`**: `im c(t,x) = im r0`. -/
theorem join_centre_height (g : Grid) (r0 : PTm 1) (t x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x)) :
    Γ ⊢[PRAAx] rationalEq (sndT (inst2 (joinCentre g r0) t x)) (sndT (inst1 r0 x)) := by
  simp only [join_centre_at]
  exact centre_height _ _ _ (family_denominator_positive g x hw hv)

/-- **The path runs to the left**: `t ≤ T` gives `re c(T,x) ≤ re c(t,x)`. -/
theorem join_centre_order (g : Grid) (r0 : PTm 1) (t T x : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (h : Γ ⊢[PRAAx] le t T) :
    Γ ⊢[PRAAx] rationalLE (fstT (inst2 (joinCentre g r0) T x))
      (fstT (inst2 (joinCentre g r0) t x)) := by
  simp only [join_centre_at]
  exact centre_order _ _ _ _ (family_denominator_positive g x hw hv)
    (family_numerator_antitone g t T x h)

/-! ## The separations at a stage -/

/-- **The separations of the centre of a stage `t ≤ T` from the gaps at the centre of the stage
`T`.** The box is the strip `|im (r0 − r)| ≤ H/S`; `Ru` has at most `Ku + 1` entries. -/
theorem join_stage_apart (g : Grid) (r0 : PTm 1) (rb Ru Rt Ku b t T x e F H S : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] le (length Ru) (succ Ku)) (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (ht : Γ ⊢[PRAAx] le t T)
    (gapU : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 (joinCentre g r0) T x)
      (entry Ru (boxRightmost Ru Ku (inst1 r0 x) H S)))) e F)
    (leftT : Γ ⊢[PRAAx] boxLeftOf Rt (inst1 r0 x) b H S)
    (gapT : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 (joinCentre g r0) T x) b)) e F)
    (gapB : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 (joinCentre g r0) T x) rb)) e F) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt (inst2 (joinCentre g r0) t x) e F :=
  centre_apart_of_gaps rb Ru Rt Ku (inst1 r0 x) b (inst2 (joinCentre g r0) t x)
    (inst2 (joinCentre g r0) T x) e F H S hF hS hN heH (join_centre_height g r0 t x hw hv)
    (join_centre_order g r0 t T x hw hv ht) gapU leftT gapT gapB

/-! ## The path hypothesis -/

/-- The hypotheses of `ModelJoinPath.joinStageBody` other than the two separations: the cap of
the polynomial part, the cap program, and the two degree conditions. -/
def joinRestBody (g : Grid) (K rb κ f r0 Ru Rt : PTm 1) (cap : PTm 2) (D : PR 3)
    (e F M L J t k x : PTm n) : Fm PTm n :=
  centreCap (polyTable (inst1 K x) (inst1 rb x) (inst1 κ x) (inst1 f x) (inst1 r0 x))
    (inst2 (joinCentre g r0) t x) e (two*F) L one ⋏
  le (modelCap (inst1 Ru x) (inst1 Rt x) e F M L) (inst2 cap t x) ⋏
  (le one (inst3 degreeProgram t (ap3 D t k x) x) ⋏
    le (modelRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (k+two)))
      (e*unit (succ (inst3 degreeProgram t (ap3 D t k x) x)))) ⋏
  (le one (inst3 degreeProgram (succ t) k x) ⋏
    le (modelRadius (inst1 Ru x) (inst1 Rt x) F M*unit (succ (k+two)))
      (e*pw J (succ (inst3 degreeProgram (succ t) k x))))

/-- `joinRestBody` at every stage `0 < t < T` of the backward schedule. -/
def joinRestInputs (g : Grid) (K rb κ f r0 Ru Rt : PTm 1) (cap : PTm 2) (D : PR 3)
    (e F M L J T P x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift T) ⟶ lt zero (var 0) ⟶
    joinRestBody g K rb κ f r0 Ru Rt cap D (Syn.shift e) (Syn.shift F) (Syn.shift M) (Syn.shift L)
      (Syn.shift J) (var 0) (horizon D (Syn.shift T) (Syn.shift P) (succ (var 0)) (Syn.shift x))
      (Syn.shift x))

/-- **The path hypothesis of the node-source continuation from the gaps at the last centre.** -/
theorem join_path_of_gaps (g : Grid) (K rb κ f r0 Ru Rt : PTm 1) (cap : PTm 2) (D : PR 3)
    (e F M L J T P x Ku b H S : PTm n)
    (hw : Γ ⊢[PRAAx] le one (scalarAt g.kernelDenominator x))
    (hv : Γ ⊢[PRAAx] le one (scalarAt g.shiftDenominator x))
    (hF : Γ ⊢[PRAAx] le one F) (hS : Γ ⊢[PRAAx] le one S)
    (hN : Γ ⊢[PRAAx] le (length (inst1 Ru x)) (succ Ku))
    (heH : Γ ⊢[PRAAx] le (e * S) (F * H))
    (gapU : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 (joinCentre g r0) T x)
      (entry (inst1 Ru x) (boxRightmost (inst1 Ru x) Ku (inst1 r0 x) H S)))) e F)
    (leftT : Γ ⊢[PRAAx] boxLeftOf (inst1 Rt x) (inst1 r0 x) b H S)
    (gapT : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 (joinCentre g r0) T x) b)) e F)
    (gapB : Γ ⊢[PRAAx] gapAbove (fstT (qsub (inst2 (joinCentre g r0) T x) (inst1 rb x))) e F)
    (rest : Γ ⊢[PRAAx] joinRestInputs g K rb κ f r0 Ru Rt cap D e F M L J T P x) :
    Γ ⊢[PRAAx] joinPathInputs g K rb κ f r0 Ru Rt cap D e F M L J T P x := by
  unfold joinPathInputs
  ipra_enter [hlt, hpos] with [hw, hv, hF, hS, hN, heH, gapU, leftT, gapT, gapB]
    using [subst_scalarAt]
  have hle : _ ⊢[PRAAx] le (succ (var 0)) (Syn.shift T) := hlt
  unfold joinStageBody
  exact .andI
    (join_stage_apart g r0 _ _ _ _ _ (var 0) (Syn.shift T) (Syn.shift x) _ _ _ _ hw hv hF hS hN
      heH (le_of_lt hlt) gapU leftT gapT gapB)
    (.andI
      (join_stage_apart g r0 _ _ _ _ _ (succ (var 0)) (Syn.shift T) (Syn.shift x) _ _ _ _ hw hv hF
        hS hN heH hle gapU leftT gapT gapB)
      ((rest.allOpen.wk.wk.impE hlt).impE hpos))

#print axioms join_centre_height
#print axioms join_centre_order
#print axioms join_stage_apart
#print axioms join_path_of_gaps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.BoxRightmostPath
