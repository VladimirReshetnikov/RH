import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPrimeWeight
import IPRADerivations.Analysis.Euler.VerticalBounds.Integrands.GaussianEulerVerticalIntegrandSquare
import IPRADerivations.Analysis.Euler.VerticalBounds.Integrands.GaussianEulerVerticalNormTransfer

/-! The pure complex powers in the Mellin endpoints have the same
named norm as their real-axis powers. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPowerProjection

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedConstantProductName (clock sample_at ordinary_product_identity)
open GaussianCoefficientNameBounds (unit)
open GaussianEulerIntegrandName (coefficient powerExponentF powerExponentData powerF powerData powerRadius
  power_regular power_input)
open GaussianEulerPowerIncrement (point)
open GaussianEulerVerticalExponentReference (source subst_source productF productData product_input
  coefficient_real_coordinate projection_equivalent)
open GaussianEulerVerticalNativeProjection (argument subst_argument)
open GaussianExponentialRealPart (squareF squareData)
open GaussianGammaRealValues (projection axisF axis_sample_at axis_regular)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianPositiveRationalLogarithm (logF)
open GaussianRationalMetric (bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ref_regular (z R B a b : PTm n) (h : Γ ⊢[PRAAx] source z R B a b) :
    Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN productF (productData z R B a b) :=
  GaussianBoundedConstantProductName.name_regular _ _ _ _ (product_input z R B a b h)

private theorem ref_power_equivalent (z R B a b : PTm n) (h : Γ ⊢[PRAAx] source z R B a b) :
    Γ ⊢[PRAAx] crossEquivalent productF powerExponentF (productData z R B a b) (powerExponentData z B a b) :=
  ordinary_product_identity logF _ _ _ (product_input z R B a b h)

private theorem ref_at (p z R B a b : PTm n) :
    Γ ⊢[PRAAx] ap2 productF p (productData z R B a b) ≐
      GaussianRationalHorner.qmul (coefficient z B) (GaussianPositiveRationalLogarithm.sample (clock p (R+one)) a b) :=
  sample_at logF p _ _ _

private theorem ref_projection_at (p z R B a b : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] projection (ap2 productF p (productData z R B a b)) ≐ ap2 productF p (productData (argument z) R B a b) := by
  let l := GaussianPositiveRationalLogarithm.sample (clock p (R+one)) a b
  let w := coefficient z B
  let w' := coefficient (argument z) B
  let q := ap2 productF p (productData (argument z) R B a b)
  have hlog : Γ ⊢[PRAAx] RationalGaussianEmbedding.axis l := GaussianPositiveRationalLogarithm.sample_axis _ _ _
  have real : Γ ⊢[PRAAx] fstT (ap2 productF p (productData z R B a b)) ≐ fstT q :=
    (congrFst (ref_at p z R B a b)).eqTrans
      ((GaussianPositiveExponentialProduct.real_product w l hlog).eqTrans
        ((RationalAlgebra.multiply_congr (coefficient_real_coordinate z B hB) (.eqRefl _)).eqTrans
          ((GaussianPositiveExponentialProduct.real_product w' l hlog).eqSymm.eqTrans (congrFst
            (ref_at p (argument z) R B a b)).eqSymm)))
  have axis : Γ ⊢[PRAAx] RationalGaussianEmbedding.axis q :=
    RationalGaussianEmbedding.axis_congr (ref_at p (argument z) R B a b).eqSymm
      (RationalGaussianEmbedding.axis_multiply _ _
        (GaussianEulerRealPowerLowerOrder.coefficient_axis (argument z) B hB
          (GaussianEulerVerticalNativeProjection.imaginary_zero z)) hlog)
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical q :=
    GaussianRationalHorner.canonical_congr (ref_at p (argument z) R B a b)
      (GaussianRationalHorner.qmul_canonical _ _)
  exact (RationalGaussianRealPart.embed_congr real).eqTrans (RationalGaussianEmbedding.canonical_axis_roundtrip q can axis)

private theorem ref_projection (z R B a b : PTm n) (h : Γ ⊢[PRAAx] source z R B a b) :
    Γ ⊢[PRAAx] crossEquivalent (axisF productF) productF (productData z R B a b) (productData (argument z) R B a b) := by
  have realSource : Γ ⊢[PRAAx] source (argument z) R B a b :=
    .andI (GaussianEulerVerticalNativeProjection.upper_source z R B h.andE₁) h.andE₂
  apply GaussianNameConjugation.equal_samples_cross _ _ _ _
    (axis_regular productF _ (ref_regular z R B a b h)) (ref_regular (argument z) R B a b realSource)
  have hs := Order.shift_one_le h.andE₁.andE₁
  refine .allI ?_
  simpa only [GaussianNameConjugation.pointwiseEqual,GaussianEulerVerticalExponentReference.subst_productData,
    subst_argument,Syn.shift] using (axis_sample_at productF (var 0)
      (productData (Syn.shift z) (Syn.shift R) (Syn.shift B) (Syn.shift a) (Syn.shift b))).eqTrans
        (ref_projection_at (var 0) (Syn.shift z) (Syn.shift R) (Syn.shift B) (Syn.shift a) (Syn.shift b) hs)

/-- The original pure log exponent projected to the real axis equals
the exponent computed with the real part of the same input. -/
theorem named_exponent_projection (z R B a b : PTm n) (h : Γ ⊢[PRAAx] source z R B a b) :
    Γ ⊢[PRAAx] crossEquivalent (axisF powerExponentF) powerExponentF
      (powerExponentData z B a b) (powerExponentData (argument z) B a b) :=
  cross_trans _ _ _ _ _ _ (projection_equivalent _ _ _ _ (cross_symm _ _ _ _ (ref_power_equivalent z R B a b h)))
    (cross_trans _ _ _ _ _ _ (ref_projection z R B a b h)
      (ref_power_equivalent (argument z) R B a b
        (.andI (GaussianEulerVerticalNativeProjection.upper_source z R B h.andE₁) h.andE₂)))

theorem original_power_square (z R B a b : PTm n) (h : Γ ⊢[PRAAx] source z R B a b) :
    Γ ⊢[PRAAx] crossEquivalent (squareF powerF) (squareF powerF)
      (squareData powerF (powerData z B a b)) (squareData powerF (powerData (argument z) B a b)) := by
  let x := powerExponentData z B a b
  let y := powerExponentData (argument z) B a b
  let r := powerRadius z B a b
  let t := powerRadius (argument z) B a b
  let F := GaussianRadiusExponentialName.nameF (axisF powerExponentF)
  have src := Prf.andI h.andE₁.andE₁ h.andE₂
  have inp := power_input z B a b src
  have real := power_input (argument z) B a b src
  have aligned := GaussianEulerVerticalExponentialSquare.projected_input powerExponentF r x inp
  have rhs := GaussianExponentialRadiusIndependence.independent_radii_proper (axisF powerExponentF) powerExponentF r t x y
    aligned real (named_exponent_projection z R B a b h)
  have left := GaussianEulerVerticalExponentialSquare.actual_exponential_square_projection powerExponentF r x inp
  have right := GaussianEulerVerticalIntegrandSquare.square_equivalent F powerF (GaussianRadiusExponentialName.data r x)
    (powerData (argument z) B a b) (GaussianRadiusExponentialName.name_regular _ _ _ aligned)
    (power_regular (argument z) B a b src) rhs
  exact cross_trans _ _ _ _ _ _ left right

/-- A certified bound for the actual real power transfers to the
complex power at the same original precision. -/
theorem power_norm_transfer (p z R B a b A D : PTm n)
    (h : Γ ⊢[PRAAx] source z R B a b) (hD : Γ ⊢[PRAAx] le one D)
    (realBound : Γ ⊢[PRAAx] bounded (point p (argument z) B a b) A D) :
    Γ ⊢[PRAAx] bounded (point p z B a b) (A*unit p+two*D) (D*unit p) := by
  have src := Prf.andI h.andE₁.andE₁ h.andE₂
  exact GaussianEulerVerticalNormTransfer.original_norm_transfer powerF powerF
    (powerData z B a b) (powerData (argument z) B a b) p A D hD
    (power_regular z B a b src) (power_regular (argument z) B a b src)
    (original_power_square z R B a b h) realBound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinPowerProjection
