import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianSignedJetQuadrature
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurGaussianDensitySample

/-! The conjugated jet norm bound is summed over the actual signed box.
Its slack is charged to the box volume, and the normalized Gaussian
reference keeps the original sampled complex density. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedJetNorm

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFactorBudget (power_positive)
open GaussianPolynomialCoefficientDifferences (scalar_scaled_difference)
open GaussianRationalAxisMajorant (dominates dominates_congr product_dominated rows)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same distance_radius_mono)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalReciprocal (power power_canonical bounded_product bound_congr)
open GaussianRationalRiemannRefinement (weight)
open GaussianRationalTupleExpansion (tupleSum)
open GaussianReconstructionRoots (norm_from_distance)
open TerminalSchurGaussianComplexMass (densityF densityPoint)
open TerminalSchurGaussianGridRadialRate (error)
open TerminalSchurGaussianMassReserve (precision)
open TerminalSchurGaussianScale (scaleNumerator)
open TerminalSchurGaussianSignedGrid (signedTensorBody)
open TerminalSchurGaussianSignedJetQuadrature (hypotheses paddedBody)
open TerminalSchurGaussianSignedRadialQuadrature (data radialBody)
open TerminalSchurGaussianTensorGrid (axisData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem width_power (C E M D : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hM : Γ ⊢[PRAAx] le one M) :
    let W := power (weight C E M) D
    Γ ⊢[PRAAx] dominates W W := by
  intro W
  let F := weight C E M
  have hEM := Common.one_le_mul E M hE hM
  have pos : Γ ⊢[PRAAx] GaussianPositiveRealArithmetic.positive F :=
    GaussianPositiveRealArithmetic.positive_congr
      (GaussianEulerDecayFactorBounds.fraction_is_radius_point C (E*M) hEM).eqSymm
      (GaussianPositiveExponentialTermBound.actual_positive_fraction C (E*M) hEM)
  have pow := GaussianPositiveRealArithmetic.positive_power F D pos
  exact .andI pow.andE₁ (.andI pow.andE₂
    (GaussianRationalExponentialMagnitude.positive_self W pow (power_canonical F D)))

private theorem scaled_norm (f g : PTm 2) (N x y S A B : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hS : Γ ⊢[PRAAx] dominates S S)
    (hj : Γ ⊢[PRAAx] rows f g N x y) (hb : Γ ⊢[PRAAx] bounded (qmul S (sum g N y)) A B) :
    Γ ⊢[PRAAx] bounded (qmul S (sum f N x)) A B := by
  have scaledRows : Γ ⊢[PRAAx] rows (multiplyBody f) (multiplyBody g) N (pairT S x) (pairT S y) := by
    unfold rows
    ipra_enter [inside] with [hj,hS] using [GaussianRationalAxisMajorant.subst_rows]
    let s (u : PTm n) := Syn.shift u
    let i : PTm (n+1) := var 0
    have row := GaussianRationalAxisMajorant.row_at f g (s N) (s x) (s y) i hj inside
    exact dominates_congr (multiply_body_at f (s S) i (s x)).eqSymm
      (multiply_body_at g (s S) i (s y)).eqSymm (product_dominated _ _ _ _ hS row)
  have goal := GaussianRationalAxisMajorant.sum_bound _ _ _ _ _ A B hB scaledRows
    (bound_congr (sum_multiply g S N y).eqSymm (.eqRefl _) (.eqRefl _) hb)
  exact bound_congr (sum_multiply f S N x) (.eqRefl _) (.eqRefl _) goal

/-- The actual complex-density-normalized jet quadrature is bounded by
the original Gaussian box magnitude plus one volume-paid observation
error, for any finite conjugated integrand with the signed row estimates. -/
theorem finite (f A B : PTm 2) (H J t p q r k l M a C E x xπ G L : PTm n)
    (hH : Γ ⊢[PRAAx] le one H) (hM : Γ ⊢[PRAAx] le one M) (ha : Γ ⊢[PRAAx] le one a)
    (hE : Γ ⊢[PRAAx] le one E) (hL : Γ ⊢[PRAAx] le one L)
    (hp : Γ ⊢[PRAAx] le k p) (hq : Γ ⊢[PRAAx] le k q) (hr : Γ ⊢[PRAAx] le k r)
    (source : Γ ⊢[PRAAx] hypotheses f A B H (two*J) M a C E x) :
    let s := precision H J t
    let c := unit s*unit s
    let d := scaleNumerator H s*scaleNumerator H s
    let D := two*J
    let y := TerminalSchurGaussianSignedGrid.data M (axisData p M a C E c d)
    let S := power (ap2 densityF l (densityPoint xπ)) J
    let W := power (weight C E M) D
    let N := pw (two*M) D
    let err := (num 5+error D)*pw (two*C) D
    let K := unit k*pw E D
    (Γ ⊢[PRAAx] bounded (qmul (tupleSum signedTensorBody (two*M) D y) S) G L) →
    (Γ ⊢[PRAAx] bounded (qmul (qmul S W) (sum f N x)) (err*L+G*K) (K*L)) := by
  intro s c d D y S W N err K mass
  let v := data r D M a C E c d
  let O := tupleSum signedTensorBody (two*M) D y
  let U := qmul W (sum radialBody N v)
  let V := qmul W (sum paddedBody N v)
  let F := pw E D
  let R := pw (two*C) D
  have hF := power_positive E D hE
  have hK := Common.one_le_mul (unit k) F (unit_positive k) hF
  have hC : Γ ⊢[PRAAx] le one c := Common.one_le_mul (unit s) (unit s) (unit_positive s) (unit_positive s)
  have hSqrt := (TerminalSchurGaussianScale.bounds H s hH).andE₁
  have hD := Common.one_le_mul _ _ hSqrt hSqrt
  have dom : Γ ⊢[PRAAx] rows f paddedBody N x v :=
    TerminalSchurGaussianSignedJetQuadrature.majorant_rows f A B H J t r D M a C E x hH hM hE source
  have dist₁ := TerminalSchurGaussianGridVolume.weighted_sum_error paddedBody radialBody D M C E v v
    (num 5) (unit r) hM hE (unit_positive r)
    (TerminalSchurGaussianSignedJetQuadrature.padded_rows_distance r D M a C E c d hM hE hD)
  have denR := Common.one_le_mul (unit r) F (unit_positive r) hF
  have paid := GaussianExponentialReference.unit_monotone hr
  have near₁ : Γ ⊢[PRAAx] distanceBounded V U (num 5*R) K :=
    distance_radius_mono _ _ _ _ _ _ denR hK
      (le_congr (by dsimp only [R,F,K]; ipra_ring) (by dsimp only [R,F,K]; ipra_ring)
        (mul_le_mul_left (num 5*R*F) paid)) dist₁
  have dist₂ := TerminalSchurGaussianSignedRadialQuadrature.distance p q r k M a C E c d D
    hM ha hE hC hD hp hq hr
  have near₂ : Γ ⊢[PRAAx] distanceBounded U O (error D*R) K :=
    distance_symmetric _ _ _ _ hK dist₂
  have near : Γ ⊢[PRAAx] distanceBounded V O err K :=
    distance_congr (.eqRefl _) (.eqRefl _) (by dsimp only [err,R]; ipra_ring) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hK near₁ near₂)
  have rho := TerminalSchurGaussianDensitySample.power_control (Γ := Γ) l J xπ
  have denError : Γ ⊢[PRAAx] distanceBounded (qmul S V) (qmul S O) err K :=
    bound_congr (scalar_scaled_difference S V O).eqSymm (by ipra_ring) (by dsimp only [K,F]; ipra_ring)
      (bounded_product _ _ _ _ _ _ (le_refl one) hK rho.andE₂ near)
  have mass' : Γ ⊢[PRAAx] bounded (qmul S O) G L :=
    bound_congr (GaussianRationalPowerAlgebra.qmul_commutative O S) (.eqRefl _) (.eqRefl _) mass
  have bound : Γ ⊢[PRAAx] bounded (qmul S V) (err*L+G*K) (K*L) :=
    norm_from_distance _ _ _ _ _ _ hK hL denError mass'
  have scale := product_dominated S W S W rho.andE₁ (width_power C E M D hE hM)
  exact scaled_norm f paddedBody N x v (qmul S W) _ _ (Common.one_le_mul K L hK hL) scale dom
    (bound_congr (qmul_associative S W (sum paddedBody N v)).eqSymm (.eqRefl _) (.eqRefl _) bound)

#print axioms finite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurGaussianSignedJetNorm
