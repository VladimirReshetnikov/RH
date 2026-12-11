import IPRADerivations.Core.EvalTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianFourierQuadraticIncrement
import IPRADerivations.Analysis.Euler.Integration.Decay.Quadrature.GaussianEulerDecayQuadratureAtZero
import IPRADerivations.Analysis.Euler.Integration.Decay.Increments.GaussianEulerDecayGlobalTaylor
import IPRADerivations.Analysis.Beta.EulerProducts.GaussianEulerBetaPrimitiveEvaluationPascal

/-! The named rational Gaussian used in the Fourier comparison has the
same finite recurrence at the first frequency cell and every later cell. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierCandidateCell

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianEulerDecayGlobalTaylor (original_decay_linear_remainder)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerDecayQuadratureAtZero (zero_observation)
open GaussianEulerIntegrandName (decayPoint subst_decayPoint)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianFourierQuadraticIncrement (original_gaussian_linear_increment)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianNameRingLaws (three)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalHorner (positive_product qadd qmul qzero)
open GaussianRationalMetric (distanceBounded qnegative_canonical)
open GaussianRationalReciprocal (bound_congr bounded_negative)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr qone qone_canonical)
open GaussianReciprocalHorner (qadd_zero_right qmul_one_right)
open MetricTactics (qnegative_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

/-- The original decay sample at a zero exponent is exactly one,
  independent of both its clock and the fraction denominator. -/
theorem zero_weight (p B c d : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] le one d) : Γ ⊢[PRAAx] weight p zero B c d ≐ qone := by
  have eq : Γ ⊢[PRAAx] c*(zero*zero) ≐ zero := by ipra_ring
  exact (congrAp2 GaussianEulerIntegrandName.decayF (.eqRefl p) (by
    ipra_congr (GaussianEulerIntegrandName.decayData (var 0) (var 1) : PTm 2)
      with [eq, .eqRefl (d*(B*B))])).eqTrans
    (zero_observation (d*(B*B)) p (positive_product _ _ hd (positive_product _ _ hB hB)))

private theorem decay_point_zero (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] decayPoint zero D ≐ qzero :=
  (qnegative_congr (GaussianGammaRationalWendelBoundary.fraction_zero D hD)).eqTrans
    GaussianEulerBetaPrimitiveEvaluationPascal.negative_zero

private theorem step_at_zero (p E B c d M : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le E M) :
    let D := d*(B*B)
    let S := c*M
    Γ ⊢[PRAAx] distanceBounded (weight p (zero+E) B c d)
      (qmul (weight p zero B c d) (qadd qone (decayPoint (two*c*zero*E) D)))
      ((three*(S*S)+three*c*D)*(E*E)*unit p+num 20*(D*D)) (D*D*unit p) := by
  intro D S
  let K := c*(E*E)
  let U := unit p
  let P := D*D*U
  let w := decayPoint K D
  have hD := positive_product (Γ := Γ) d (B*B) hd (positive_product _ _ hB hB)
  have hP := positive_product (Γ := Γ) (D*D) U (positive_product _ _ hD hD) (unit_positive p)
  have step := original_decay_linear_remainder K D p hD
  have near : Γ ⊢[PRAAx] distanceBounded (qadd qone w) qone K D :=
    bound_congr (qadd_sub_cancel qone w (qnegative_canonical _)).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_negative _ _ _ hD (bound_congr (fraction_is_radius_point K D hD).eqSymm
        (.eqRefl _) (.eqRefl _) (radius_bounded K D hD)))
  have aligned := distance_radius_mono _ _ K D (K*D*U) P hD hP
    (le_congr (by unfold P; ipra_ring) (.eqRefl _) (le_refl _)) near
  have combined := distance_triangle_same _ _ _ _ _ P hP step aligned
  have prodCap : Γ ⊢[PRAAx] le K (S*E) :=
    le_congr (.eqRefl _) (by unfold S; ipra_ring) (mul_le_mul_left c (mul_le_mul_left E cap))
  have pay : Γ ⊢[PRAAx] le ((num 3*(K*K)*U+two*(D*D)+K*D*U)*P)
      (((three*(S*S)+three*c*D)*(E*E)*U+num 20*(D*D))*P) := by
    unfold three
    apply mul_le_mul_right
    have cap2 := Common.mul_le_mul prodCap prodCap
    change Γ ⊢[PRAAx] le (num 3*(K*K)*U+two*(D*D)+(c*(E*E))*D*U)
      (((two+one)*(S*S)+(two+one)*c*D)*(E*E)*U+num 20*(D*D))
    ipra_le 3*(𝔞 U)*sl cap2 + 2*(𝔞 c)*(𝔞 D)*(𝔞 E)^2*(𝔞 U) + 18*(𝔞 D)^2
  have right : Γ ⊢[PRAAx] qmul (weight p zero B c d) (qadd qone (decayPoint (two*c*zero*E) D)) ≐ qone := by
    have eq : Γ ⊢[PRAAx] decayPoint (two*c*zero*E) D ≐ decayPoint zero D := by
      ipra_congr (decayPoint (var 0) (var 1) : PTm 2) with [by ipra_ring, .eqRefl D]
    exact (qmul_congr (zero_weight p B c d hB hd)
      ((qadd_congr (.eqRefl qone) (eq.eqTrans (decay_point_zero D hD))).eqTrans
        (qadd_zero_right qone qone_canonical))).eqTrans (qmul_one_right qone qone_canonical)
  have read : Γ ⊢[PRAAx] weight p (zero+E) B c d ≐ weight p E B c d := by
    ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl p, zero_add E, .eqRefl B, .eqRefl c, .eqRefl d]
  exact distance_congr read.eqSymm right.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono _ _ _ _ _ _ hP hP pay combined)

/-- The finite Gaussian recurrence with its quadratic error is valid
also at the zero-frequency cell. -/
theorem nonnegative_gaussian_linear_increment (p A E B c d M : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hB : Γ ⊢[PRAAx] le one B) (hc : Γ ⊢[PRAAx] le one c) (hd : Γ ⊢[PRAAx] le one d)
    (cap : Γ ⊢[PRAAx] le (two*A+E) M)
    (small : Γ ⊢[PRAAx] le (c*(E*(two*A+E))) (d*(B*B))) :
    let D := d*(B*B)
    let S := c*M
    Γ ⊢[PRAAx] distanceBounded (weight p (A+E) B c d)
      (qmul (weight p A B c d) (qadd qone (decayPoint (two*c*A*E) D)))
      ((three*(S*S)+three*c*D)*(E*E)*unit p+num 20*(D*D)) (D*D*unit p) := by
  intro D S
  refine (zero_or_succ (Γ := Γ) A).orE ?_ ?_
  · let Δ := (A ≐ zero) :: Γ
    have hA : Δ ⊢[PRAAx] A ≐ zero := Prf.hyp0
    have hc' : Δ ⊢[PRAAx] le E M := le_trans (le_add_left E (two*A)) cap.wk
    have left : Δ ⊢[PRAAx] weight p (A+E) B c d ≐ weight p (zero+E) B c d := by
      ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl p, congrAdd hA (.eqRefl E), .eqRefl B, .eqRefl c, .eqRefl d]
    have old : Δ ⊢[PRAAx] weight p A B c d ≐ weight p zero B c d := by
      ipra_congr (weight (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
        with [.eqRefl p, hA, .eqRefl B, .eqRefl c, .eqRefl d]
    have drift : Δ ⊢[PRAAx] decayPoint (two*c*A*E) D ≐ decayPoint (two*c*zero*E) D := by
      ipra_congr (decayPoint (var 0) (var 1) : PTm 2)
        with [congrMul (congrMul (.eqRefl (two*c)) hA) (.eqRefl E), .eqRefl D]
    exact distance_congr left.eqSymm (qmul_congr old (qadd_congr (.eqRefl qone) drift)).eqSymm
      (.eqRefl _) (.eqRefl _) (step_at_zero p E B c d M hB.wk hd.wk hc')
  · have hA : (A ≐ succ (pred A)) :: Γ ⊢[PRAAx] A ≐ succ (pred A) := Prf.hyp0
    have positive := le_congr (.eqRefl one) hA.eqSymm (Common.one_le_succ (pred A))
    exact original_gaussian_linear_increment p A E B c d M positive hE.wk hB.wk hc.wk hd.wk cap.wk small.wk

#print axioms zero_weight
#print axioms nonnegative_gaussian_linear_increment

end LeanProofs.IPRA.Analysis.GaussianFourierCandidateCell
