import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianProductCancellation
import IPRADerivations.Analysis.Trigonometry.Cyclic.SineProducts.GaussianCyclicOriginalSineProduct

/-!
# The exact ratio for the original finite sine product

A finite induction cancels one factor of two per original sine
observation. Thus the cofinal error for the actual sine product
has center the literal Gaussian rational `(N+1)/2^N`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace LeanProofs.IPRA.Analysis.GaussianCyclicSineProductRatio

open_ipra
open GaussianDominantPairAlgebra (radius_congr radius_multiply)
open ComplexLogarithmRemainder (oneCode scale)
open GaussianCyclicOriginalSineProduct (originalF doubledF original_at doubled_at budget actual_doubled_product_error)
open GaussianCyclicSineProductNormalization (clock)
open GaussianCyclicSineProductSquare (data)
open GaussianCyclicFullHalfAngle (sineSample)
open GaussianNamedFiniteProduct (sample sample_zero sample_succ)
open GaussianRationalHorner (qmul ofGaussian)
open GaussianRationalReciprocal (qone)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qmul_congr qone_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative qmul_shuffle)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianApproximateInverseDistance (multiply_distance)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def half (k : PTm n) : PTm n := ofGaussian oneCode (unit k)
def ratio (N : PTm n) : PTm n := ofGaussian (scale (succ N) oneCode) (unit N)
def halfPoint : PTm n := ofGaussian oneCode two

ipra_subst half

private theorem unit_succ (k : PTm n) : Γ ⊢[PRAAx] unit (succ k) ≐ unit k*two :=
  pw_succ _ _

private theorem half_zero : Γ ⊢[PRAAx] half (zero : PTm n) ≐ qone :=
  radius_congr (.eqRefl one) (pw_zero two)

private theorem half_succ (k : PTm n) : Γ ⊢[PRAAx] half (succ k) ≐ qmul (half k) halfPoint :=
  (radius_congr (one_mul one).eqSymm (unit_succ k)).eqTrans
    (radius_multiply one (unit k) one two (unit_positive k) Common.one_le_two).eqSymm

private theorem half_bound (k : PTm n) : Γ ⊢[PRAAx] bounded (half k) one one :=
  GaussianRadiusBounds.unit_radius one (unit k) (unit_positive k) (unit_positive k)

private theorem half_natural (m k : PTm n) :
    Γ ⊢[PRAAx] qmul (half k) (naturalPoint m) ≐ ofGaussian (scale m oneCode) (unit k) := by
  have hk := unit_positive (Γ := Γ) k
  exact (qmul_commutative (half k) (naturalPoint m)).eqTrans
    ((qmul_congr (GaussianNaturalFraction.natural_radius m) (.eqRefl (half k))).eqTrans
      ((GaussianNaturalFraction.radius_scale_left m one _ hk).eqTrans
        ((radius_congr (Common.mul_one_right m) (.eqRefl _)).eqTrans
          (GaussianNaturalFraction.fraction_is_radius_point m _ hk).eqSymm)))

private theorem unscale_row (p N x i : PTm n) :
    Γ ⊢[PRAAx] qmul halfPoint (ap3 doubledF p i (data N x)) ≐ ap3 originalF p i (data N x) := by
  let r := succ (GaussianCyclicSineProductSquare.index N i)
  let m := succ N
  let a := sineSample p r m x
  have hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical a := GaussianNamedSineFromExponential.sine_canonical
    GaussianCyclicExponentialRoots.angleF GaussianArctangentExponentialPeriod.fullTurnRadius
    (GaussianCyclicExponentialRoots.angleData r (two*m) x) p
  exact (qmul_congr (.eqRefl _) (doubled_at p N x i)).eqTrans
    ((GaussianProductCancellation.half_double a hc).eqTrans (original_at p N x i).eqSymm)

private def law (p k d : PTm n) : Fm PTm n :=
  qmul (half k) (sample doubledF p k d) ≐ sample originalF p k d

@[simp] private theorem subst_law {L : ℕ} (σ : Fin n → PTm L) (p k d : PTm n) :
    (law p k d).subst σ = law (Syn.subst σ p) (Syn.subst σ k) (Syn.subst σ d) := by simp [law]

theorem unscale_product (p N x k : PTm n) :
    Γ ⊢[PRAAx] qmul (half k) (sample doubledF p k (data N x)) ≐ sample originalF p k (data N x) := by
  have all : Γ ⊢[PRAAx] .all (law (Syn.shift p) (var 0) (Syn.shift (data N x))) := by
    ipra_qfind [subst_law, GaussianCyclicSineProductSquare.subst_data]
    · exact (qmul_congr half_zero (sample_zero doubledF p (data N x))).eqTrans
        ((qmul_one_right _ qone_canonical).eqTrans (sample_zero originalF p (data N x)).eqSymm)
    · let P := Syn.shift p
      let M := Syn.shift N
      let X := Syn.shift x
      let j : PTm (n+1) := var 0
      let d := data M X
      let Δ := law P j d :: Γ.map Fm.shift
      have ih : Δ ⊢[PRAAx] law P j d := Prf.hyp0
      have result : Δ ⊢[PRAAx] law P (succ j) d :=
        (qmul_congr (half_succ j) (sample_succ doubledF P j d)).eqTrans
          ((qmul_shuffle _ _ _ _).eqTrans ((qmul_congr ih (unscale_row P M X j)).eqTrans
            (sample_succ originalF P j d).eqSymm))
      simpa [Δ,d,P,j,M,X,Syn.shift] using result
  change Γ ⊢[PRAAx] law p k (data N x)
  simpa only [subst_law,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE k

theorem original_product_error (p N x : PTm n) :
    Γ ⊢[PRAAx] distanceBounded (ratio N)
      (sample originalF (clock p (succ N)) N (data N x)) (budget N) (unit (clock p (succ N))) := by
  let q := clock p (succ N)
  exact distance_congr (half_natural (succ N) N) (unscale_product q N x N) (one_mul _) (.eqRefl _)
    (multiply_distance (half N) _ _ one (budget N) (unit q) (unit_positive q) (half_bound N)
      (actual_doubled_product_error p N x))

theorem original_cyclic_sine_product_ratio_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (distanceBounded (ratio (var 1))
        (sample originalF (clock (var 2) (succ (var 1))) (var 1) (data (var 1) (var 0)))
        (budget (var 1)) (unit (clock (var 2) (succ (var 1))))) :=
  closeUniv 3 (original_product_error _ _ _)

end LeanProofs.IPRA.Analysis.GaussianCyclicSineProductRatio
