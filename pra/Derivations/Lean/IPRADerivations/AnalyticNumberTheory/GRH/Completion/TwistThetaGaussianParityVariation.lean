import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaGaussianVariation
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator
import IPRADerivations.Core.InductTactics

/-! The degree-zero and degree-one monomials preserve a polynomial
variation budget for the actual Gaussian theta weights. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianParityVariation

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_one)
open GaussianRationalHorner (qmul ofGaussian_canonical)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (power powerF power_zero qone qone_bounded bound_congr)
open GaussianRationalPowerAlgebra (power_one)
open GaussianRationalDistanceOrder (distance_congr distance_radius_scale distance_radius_mono_same
  distance_triangle_same)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalSyntheticDivision (qsub_congr)
open GaussianReciprocalHorner (qsub_add_cancel)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open GaussianNameRingLaws (product_left_error product_right_error)
open GaussianNamedSmallPerturbationTransport (budgetNumerator budgetDenominator denominator_positive)
open TwistThetaOriginalGaussian (weightF weightData)
open TwistThetaGaussianShiftIdentity (piBound squareIncrement)
open TwistThetaGaussianVariation (unit_sample original_gaussian_variation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (A B j x p : PTm n) : PTm n :=
  qmul (power (radiusPoint A B) j) (ap2 weightF p (weightData A B x))

def errorNumerator (A E B x M p q : PTm n) : PTm n :=
  E*(B*unit p*unit q)+M*budgetNumerator p q (squareIncrement A E*piBound x) (B*B) one

ipra_subst sample [subst_ap2, TwistThetaOriginalGaussian.subst_weightData]
ipra_subst errorNumerator [GaussianNamedSmallPerturbationTransport.subst_budgetNumerator,
  TwistThetaGaussianShiftIdentity.subst_squareIncrement, GaussianNameBounds.subst_U]

private theorem radius_shift (A E B : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] distanceBounded (radiusPoint (A+E) B) (radiusPoint A B) E B := by
  have right := (radius_add_same E A B hB).eqTrans
    (GaussianDominantPairAlgebra.radius_congr (add_comm E A) (.eqRefl B))
  have read := (qsub_congr right.eqSymm (.eqRefl _)).eqTrans
    (qsub_add_cancel _ _ (ofGaussian_canonical _ _ hB))
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded E B hB)

private theorem monomial_variation (A E B j M : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] le j one)
    (cap : Γ ⊢[PRAAx] le A (M*B)) :
    Γ ⊢[PRAAx] bounded (power (radiusPoint A B) j) M one ⋏
      distanceBounded (power (radiusPoint (A+E) B) j) (power (radiusPoint A B) j) E B := by
  ipra_cases (lt_or_eq_of_le hj) as [low, o] with [hB, hM, cap]
  · have z := le_antisymm (Order.le_of_lt_succ low) (zero_le j)
    have readA := (congrAp2 powerF z (.eqRefl (radiusPoint A B))).eqTrans (power_zero _)
    have readB := (congrAp2 powerF z (.eqRefl (radiusPoint (A+E) B))).eqTrans (power_zero _)
    exact .andI (bound_congr readA.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one hM qone_bounded))
      (distance_congr readB.eqSymm readA.eqSymm (.eqRefl _) (.eqRefl _)
        (distance_radius_mono_same hB (zero_le E) (distance_refl_zero qone B hB)))
  · have readA := (congrAp2 powerF o (.eqRefl (radiusPoint A B))).eqTrans
      (power_one _ (ofGaussian_canonical _ _ hB))
    have readB := (congrAp2 powerF o (.eqRefl (radiusPoint (A+E) B))).eqTrans
      (power_one _ (ofGaussian_canonical _ _ hB))
    exact .andI (bound_congr readA.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ hB (le_refl one)
        (le_congr (Common.mul_one_right A).eqSymm (.eqRefl _) cap) (radius_bounded A B hB)))
      (distance_congr readB.eqSymm readA.eqSymm (.eqRefl _) (.eqRefl _) (radius_shift A E B hB))

/-- The parity-weighted original observations vary by at most
`E/B + M*(3*E*(2*A+E)*piBound/B² + 2^(-p) + 2^(-q))`. -/
theorem original_weight_variation (A E B j x M p q : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] le j one)
    (cap : Γ ⊢[PRAAx] le A (M*B)) (small : Γ ⊢[PRAAx] le (squareIncrement A E*piBound x) (B*B)) :
    Γ ⊢[PRAAx] distanceBounded (sample (A+E) B j x p) (sample A B j x q)
      (errorNumerator A E B x M p q) (budgetDenominator p q (B*B)) := by
  let a := power (radiusPoint (A+E) B) j
  let b := power (radiusPoint A B) j
  let u := ap2 weightF p (weightData (A+E) B x)
  let v := ap2 weightF q (weightData A B x)
  let D := budgetDenominator p q (B*B)
  let scale := B*unit p*unit q
  have hBB : Γ ⊢[PRAAx] le one (B*B) := by ipra_pos with [hB]
  have hD := denominator_positive p q (B*B) hBB
  have hScale : Γ ⊢[PRAAx] le one scale := by ipra_pos with [hB, unit_positive (Γ := Γ) p, unit_positive (Γ := Γ) q] using [scale]
  have hUnit := (unit_sample (A+E) B x p hB).andE₂
  have monomial := monomial_variation A E B j M hB hM hj cap
  have left := product_left_error a b u E B one M hB monomial.andE₂ hUnit monomial.andE₁
  have leftAt : Γ ⊢[PRAAx] distanceBounded (qmul a u) (qmul b u) (E*scale) D :=
    distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring)
      (by dsimp only [D, scale, budgetDenominator]; ipra_ring) (distance_radius_scale hB hScale left)
  have right := product_right_error b u v _ D one M hD
    (original_gaussian_variation A E B x p q hB small) hUnit monomial.andE₁
  exact distance_triangle_same _ _ _ _ _ _ hD leftAt right

#print axioms original_weight_variation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaGaussianParityVariation
