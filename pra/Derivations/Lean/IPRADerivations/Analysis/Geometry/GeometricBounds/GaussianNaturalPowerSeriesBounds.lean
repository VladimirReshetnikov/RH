import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianNaturalPowerSeries
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Foundations.SignedWeightedSum
import IPRADerivations.Core.BinderTactics

/-! Scaling the coefficients of a finite power series and bounding the
change in its value when the base moves inside a fixed disk. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.Analysis.GaussianNaturalPowerSeriesBounds

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCopies (constant_at)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open GaussianNaturalPowerSeries (powerRow powerSeries power_series_row power_series_add)
open GaussianCoefficientNameBounds (bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_multiply subst_radiusPoint)
open GaussianNaturalFraction (radius_rescale radius_scale_left)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalFiniteSum (multiply_body_at sum_multiply termsEqual)
open GaussianRationalHorner (positive_product qadd qmul)
open GaussianRationalMetric (bounded distanceBounded shift_bounded_one shift_distanceBounded)
open GaussianRationalPowerDifference (budget power_distance_bound)
open GaussianRationalReciprocal (power)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Each of the first N natural coefficients is at most C. -/
def sourceBound (f : PTm 2) (N x C : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ le (inst2 f (var 0) (Syn.shift x)) (Syn.shift C))

ipra_subst sourceBound [Syn.subst_shift, Syn.shift_subst]

/-- Moving the base of the finite series costs one uniform power
difference per original row. The coefficients and cutoff are unchanged. -/
theorem power_series_distance (f : PTm 2) (N x z w R E Q U : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hQ : Γ ⊢[PRAAx] le one Q)
    (hz : Γ ⊢[PRAAx] bounded z R one) (hw : Γ ⊢[PRAAx] bounded w R one)
    (hnear : Γ ⊢[PRAAx] distanceBounded z w E Q) (hSource : Γ ⊢[PRAAx] sourceBound f N x U) :
    Γ ⊢[PRAAx] distanceBounded (powerSeries f N x z) (powerSeries f N x w) (N*(U*(N*pw R N*E))) Q := by
  let F := powerRow f; let A := U*(N*pw R N*E)
  refine GaussianRationalRiemannRefinement.sum_distance F F N (pairT x z) (pairT x w) A Q hQ ?_
  ipra_enter [hi]
  let s (t : PTm n) := Syn.shift t; let i : PTm (n+1) := var 0
  let Δ := lt i (s N) :: Γ.map Fm.shift
  have hQ' : Δ ⊢[PRAAx] le one (s Q) := (Order.shift_one_le hQ).wk
  have amp : Δ ⊢[PRAAx] bounded (radiusPoint (inst2 f i (s x)) one) (s U) one :=
    bounded_radius_mono_one (hSource.allOpen.wk.impE hi) (radius_bounded _ one (le_refl one))
  have pure := power_distance_bound (s z) (s w) (s R) (s E) (s Q) i hQ'
    (shift_bounded_one hz).wk (shift_bounded_one hw).wk (shift_distanceBounded hnear).wk
  have before : Δ ⊢[PRAAx] le (pred i) i :=
    le_congr ((monus_succ i zero).eqTrans (congrPred (monus_zero i))) (.eqRefl _) (Common.monus_le_self i one)
  have size : Δ ⊢[PRAAx] le (budget (s R) (s E) i) (s N*pw (s R) (s N)*s E) :=
    mul_le_mul_right (s E) (Common.mul_le_mul (le_of_lt hi)
      (pw_le_pw_exp (Order.shift_one_le hR).wk (le_trans before (le_of_lt hi))))
  simpa only [Δ,s,i,F,A,Syn.shift,subst_pairT,PTm.subst_mul,pw,subst_ap2] using
    distance_congr (power_series_row (Γ := Δ) f i (s x) (s z)).eqSymm
      (power_series_row f i (s x) (s w)).eqSymm (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hQ' (mul_le_mul_left (s U) size) (distance_mul_left_one hQ' amp pure))

theorem scalarAt_mul (s t : PTm 1) (x : PTm n) : scalarAt (s*t) x = scalarAt s x*scalarAt t x :=
  PTm.subst_mul (fun _ => x) s t

/-- Scale a natural coefficient column by a scalar program on its
common input. -/
def scaledColumn (s : PTm 1) (f : PTm 2) : PTm 2 := scalarAt s (var 1)*f

theorem scaledColumn_at (s : PTm 1) (f : PTm 2) (i x : PTm n) :
    inst2 (scaledColumn s f) i x = scalarAt s x*inst2 f i x := by
  rw [scaledColumn, SumTactics.inst2_mul, constant_at]

theorem power_series_scale (s : PTm 1) (f : PTm 2) (N x b : PTm n) :
    Γ ⊢[PRAAx] powerSeries (scaledColumn s f) N x b ≐
      qmul (radiusPoint (scalarAt s x) one) (powerSeries f N x b) := by
  let F := powerRow f; let y := pairT x b; let a := radiusPoint (scalarAt s x) one
  refine (GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans (sum_multiply F a N y)
  unfold termsEqual; ipra_enter [_index] using [y,a,subst_pairT,subst_scalarAt,subst_radiusPoint]
  let sh (t : PTm n) := Syn.shift t; let i : PTm (n+1) := var 0
  let C := scalarAt s (sh x); let u := radiusPoint C one; let d := power (sh b) i
  let Δ := lt i (sh N) :: Γ.map Fm.shift
  refine (power_series_row (scaledColumn s f) i (sh x) (sh b)).eqTrans ?_
  rw [scaledColumn_at]
  have scale : Δ ⊢[PRAAx] qmul u (radiusPoint (inst2 f i (sh x)) one) ≐ radiusPoint (C*inst2 f i (sh x)) one :=
    radius_scale_left C (inst2 f i (sh x)) one (le_refl one)
  exact (qmul_congr scale.eqSymm (.eqRefl d)).eqTrans ((qmul_associative u _ d).eqTrans
    ((qmul_congr (.eqRefl u) (power_series_row f i (sh x) (sh b)).eqSymm).eqTrans
      (multiply_body_at F u i (pairT (sh x) (sh b))).eqSymm))

/-- Evaluate a linear combination of two columns with a common input. -/
theorem power_series_add_scaled (s t : PTm 1) (f g : PTm 2) (N x b : PTm n) :
    Γ ⊢[PRAAx] powerSeries (scaledColumn s f+scaledColumn t g) N x b ≐
      qadd (qmul (radiusPoint (scalarAt s x) one) (powerSeries f N x b))
        (qmul (radiusPoint (scalarAt t x) one) (powerSeries g N x b)) :=
  (power_series_add _ _ N x b).eqTrans
    (qadd_congr (power_series_scale s f N x b) (power_series_scale t g N x b))

/-- Cancel a common factor from the scalar multiplying a single term. -/
theorem rescale_monomial (A M D C R y : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (hR : Γ ⊢[PRAAx] le one R)
    (hA : Γ ⊢[PRAAx] A ≐ D*R) (hM : Γ ⊢[PRAAx] M ≐ C*R) :
    Γ ⊢[PRAAx] qmul (radiusPoint one A) (qmul (radiusPoint M one) y) ≐ qmul (radiusPoint C D) y := by
  have q := (radius_multiply one (D*R) (C*R) one (positive_product _ _ hD hR) (le_refl one)).eqTrans
    ((radius_congr (one_mul _) (Common.mul_one_right _)).eqTrans (radius_rescale C D R hD hR))
  exact (qmul_associative _ _ y).eqSymm.eqTrans
    (qmul_congr ((qmul_congr (radius_congr (.eqRefl _) hA) (radius_congr hM (.eqRefl _))).eqTrans q) (.eqRefl y))

#print axioms power_series_distance
#print axioms power_series_add_scaled

end LeanProofs.IPRA.Analysis.GaussianNaturalPowerSeriesBounds
