import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalFiniteGeometric
import IPRADerivations.Analysis.Integration.RiemannSums.GaussianRationalRiemannRefinement
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalInvertibleNorm
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerBounds
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Core.BinderTactics

/-! The finite geometric quotient and its distance from the integer term count. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianGeometricSlope

open_ipra
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_mono_same norm_from_distance_same)
open GaussianRationalFiniteGeometric (finite geometricSum)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (ofGaussian_canonical qmul)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalLowerBounds (lower reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded subst_distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (budget power_distance_bound unit_disk_power_difference)
open GaussianRationalReciprocal (power qone qone_bounded reciprocal subst_qone)
open GaussianRationalRiemannRefinement (constantBody)
open GaussianRationalRoundedPower (multiplication_difference qone_power)
open GaussianRationalSyntheticDivision (qmul_congr reverse_difference)
open GaussianReciprocalHorner (qmul_one_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slope (u i : PTm n) : PTm n := qmul (reciprocal (qsub u qone)) (qsub (power u i) qone)

ipra_subst slope

/-- Reverse both differences in the finite geometric identity. -/
theorem geometric_factor (u i : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub u qone) (geometricSum u i) ≐ qsub (power u i) qone := by
  let S := geometricSum u i
  have h := (multiplication_difference (Γ := Γ) S qone u).eqTrans
    ((qmul_commutative S _).eqTrans (finite u i))
  exact (qmul_commutative _ S).eqTrans ((multiplication_difference S u qone).eqSymm.eqTrans
    ((reverse_difference _ _).eqTrans
      ((RationalGaussianEmbedding.negative_congr h).eqTrans (reverse_difference qone (power u i)).eqSymm)))

theorem slope_eq_sum (u i D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] lower (qsub u qone) one D) :
    Γ ⊢[PRAAx] slope u i ≐ geometricSum u i := by
  let d := qsub u qone
  let v := reciprocal d
  let S := geometricSum u i
  have inverse : Γ ⊢[PRAAx] qmul v d ≐ qone :=
    (qmul_commutative v d).eqTrans (reciprocal_identity_of_lower d one D (le_refl one) hD h)
  exact (qmul_congr (.eqRefl v) (geometric_factor u i).eqSymm).eqTrans
    (qmul_roundtrip v d S inverse (GaussianRationalFiniteSum.sum_canonical _ _ _))

private theorem constant_sum_index (i : PTm n) :
    Γ ⊢[PRAAx] sum constantBody i qone ≐ radiusPoint i one :=
  (GaussianRationalRiemannRefinement.constant_sum qone i).eqTrans
    ((GaussianNaturalFraction.natScale_at_radius i qone).eqTrans
      (qmul_one_right _ (ofGaussian_canonical _ _ (le_refl one))))

/-- Each unit-disk factor in the geometric sum differs from one by at most
its exponent times the input step bound. The sum pays a quadratic budget. -/
theorem geometric_sum_near_index (u i A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hu : Γ ⊢[PRAAx] bounded u one one)
    (hstep : Γ ⊢[PRAAx] distanceBounded u qone A B) :
    Γ ⊢[PRAAx] distanceBounded (geometricSum u i) (radiusPoint i one) (i*(i*A)) B := by
  refine distance_congr (.eqRefl _) (constant_sum_index i) (.eqRefl _) (.eqRefl _)
    (GaussianRationalRiemannRefinement.sum_distance GaussianRationalFiniteGeometric.body
      constantBody i u qone (i*A) B hB ?_)
  ipra_enter [hj] with [hB,hu,hstep] using [subst_bounded, subst_distanceBounded, subst_qone]
  let j : PTm (n+1) := var 0
  have near := unit_disk_power_difference (Syn.shift u) qone (Syn.shift A) (Syn.shift B)
    j hB hu qone_bounded hstep
  exact distance_radius_mono_same hB (mul_le_mul_right (Syn.shift A) (le_of_lt hj))
    (distance_congr (.eqRefl _) (qone_power j) (.eqRefl _) (.eqRefl _) near)

theorem power_error_at_prefix (u i N k A B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded u one one)
    (hne : Γ ⊢[PRAAx] lower (qsub u qone) one D)
    (hstep : Γ ⊢[PRAAx] distanceBounded u qone A B)
    (hi : Γ ⊢[PRAAx] le i N) (hsmall : Γ ⊢[PRAAx] le (N*A) B) :
    Γ ⊢[PRAAx] distanceBounded (power (slope u i) k) (power (radiusPoint i one) k)
      (budget (N+N) (N*(N*A)) k) B := by
  let I := radiusPoint i one
  let L := slope u i
  have size : Γ ⊢[PRAAx] le (i*A) (N*A) := mul_le_mul_right A hi
  have orig : Γ ⊢[PRAAx] distanceBounded L I (i*(i*A)) B :=
    distance_congr (slope_eq_sum u i D hD hne).eqSymm (.eqRefl I) (.eqRefl _) (.eqRefl _)
      (geometric_sum_near_index u i A B hB hu hstep)
  have nearAtOne : Γ ⊢[PRAAx] distanceBounded L I i one :=
    distance_radius_mono _ _ _ _ _ _ hB (le_refl one)
      (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _)
        (mul_le_mul_left i (le_trans size hsmall))) orig
  have enlarged := distance_radius_mono_same hB
    (Common.mul_le_mul hi size) orig
  have hI := radius_bounded i one (le_refl (Γ := Γ) one)
  have hL : Γ ⊢[PRAAx] bounded L (N+N) one :=
    GaussianCoefficientNameBounds.bounded_radius_mono_same (le_refl one)
      (add_le_add₂ hi hi) (norm_from_distance_same (le_refl one) nearAtOne hI)
  have hi' : Γ ⊢[PRAAx] le i (N+N) := le_trans hi (le_add_right N N)
  exact power_distance_bound L I (N+N) (N*(N*A)) B k hB hL
    (GaussianCoefficientNameBounds.bounded_radius_mono_same (le_refl one) hi' hI) enlarged

theorem normalized_power_near_index (u i k A B D : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hD : Γ ⊢[PRAAx] le one D)
    (hu : Γ ⊢[PRAAx] bounded u one one)
    (hne : Γ ⊢[PRAAx] lower (qsub u qone) one D)
    (hstep : Γ ⊢[PRAAx] distanceBounded u qone A B) (hsmall : Γ ⊢[PRAAx] le (i*A) B) :
    Γ ⊢[PRAAx] distanceBounded (power (slope u i) k) (power (radiusPoint i one) k)
      (budget (i+i) (i*(i*A)) k) B :=
  power_error_at_prefix u i i k A B D hB hD hu hne hstep (le_refl i) hsmall

end LeanProofs.IPRA.Analysis.GaussianGeometricSlope
