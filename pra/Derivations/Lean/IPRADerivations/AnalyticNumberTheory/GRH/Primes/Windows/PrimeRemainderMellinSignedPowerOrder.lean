import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderMellinPowerProjection

/-! Signed exponent order for the original real pure power at time
at least one, with a common rational log sample in each comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinSignedPowerOrder

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBoundedConstantProductName (clock sample_at ordinary_product_identity)
open GaussianEulerIntegrandName
  (coefficient powerF powerData powerExponentF powerExponentData powerRadius power_input)
open GaussianEulerVerticalExponentReference (source)
open GaussianNamedPositiveExponentialOrder (sampleOrder realOrder)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans cross_to_diagonal)
open GaussianGammaCanonicalExponent (constantF constant_regular)
open GaussianEulerUpperPowerOrder (logarithmF inputF)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalGaussianEmbedding (axis subst_axis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev productF : PR 2 := inputF
private def productData (z R B a b : PTm n) : PTm n :=
  GaussianBoundedConstantProductName.data (R+one) (coefficient z B) (GaussianHarmonicLogarithmName.data a b)
ipra_subst productData

private theorem ref_cross (z R B a b : PTm n) (h : Γ ⊢[PRAAx] source z R B a b) :
    Γ ⊢[PRAAx] crossEquivalent productF powerExponentF (productData z R B a b) (powerExponentData z B a b) := by
  let c := coefficient z B
  let x := GaussianHarmonicLogarithmName.data a b
  let y := GaussianPositiveRationalLogarithm.data a b
  have hx := GaussianHarmonicLogarithmName.name_regular a b h.andE₂
  have hy := GaussianPositiveRationalLogarithm.name_regular a b h.andE₂
  have mul := ordinary_product_identity logarithmF (R+one) c x
    (.andI hx (GaussianEulerIntegrandName.coefficient_bound z R B h.andE₁.andE₁ h.andE₁.andE₂))
  have log := cross_symm _ _ _ _ (GaussianHarmonicLogarithmName.cross_original a b h.andE₂)
  have transfer := GaussianNameArithmetic.multiply_equivalent constantF constantF logarithmF
    GaussianPositiveRationalLogarithm.logF c c x y
    (constant_regular c) (constant_regular c) hx hy
    (GaussianNameEquivalence.diagonal_refl constantF c) (cross_to_diagonal _ _ _ _ log)
  exact cross_trans _ _ _ _ _ _ mul transfer

private theorem pure_orders_at (p z B w D R a b : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (fstT (coefficient z B)) (fstT (coefficient w D))) (ht : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] rationalLE (fstT (ap2 productF p (productData z R B a b)))
      (fstT (ap2 productF p (productData w R D a b))) := by
  let q := clock p (R+one)
  let l := GaussianHarmonicLogarithmName.sample q a b
  have axisLog : Γ ⊢[PRAAx] axis l := (GaussianHarmonicLogarithmName.sample_real _ _ _).andE₂
  have pl := (congrFst (sample_at (Γ := Γ) logarithmF p (R+one) (coefficient z B)
    (GaussianHarmonicLogarithmName.data a b))).eqTrans
    ((GaussianPositiveExponentialProduct.real_product (coefficient z B) l axisLog).eqTrans
      (RationalAlgebra.multiply_commutative _ _))
  have pr := (congrFst (sample_at (Γ := Γ) logarithmF p (R+one) (coefficient w D)
    (GaussianHarmonicLogarithmName.data a b))).eqTrans
    ((GaussianPositiveExponentialProduct.real_product (coefficient w D) l axisLog).eqTrans
      (RationalAlgebra.multiply_commutative _ _))
  have raw := RationalArithmetic.multiply_monotone (fstT l) (fstT (coefficient z B)) (fstT (coefficient w D))
    (GaussianEulerUpperPowerCoefficients.harmonic_sample_nonnegative q a b ht).andE₂ h
  exact rationalLE_congr pl.eqSymm pr.eqSymm raw

private theorem pure_orders (z B w D R a b : PTm n)
    (h : Γ ⊢[PRAAx] rationalLE (fstT (coefficient z B)) (fstT (coefficient w D))) (ht : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] sampleOrder productF productF (productData z R B a b) (productData w R D a b) := by
  refine .allI ?_
  have hs : Γ.map Fm.shift ⊢[PRAAx] rationalLE (fstT (coefficient (Syn.shift z) (Syn.shift B)))
      (fstT (coefficient (Syn.shift w) (Syn.shift D))) := by
    simpa only [Fm.shift,Syn.shift,RationalArgmin.subst_rationalLE,subst_fstT,GaussianEulerIntegrandName.subst_coefficient] using h.shift
  have ts : Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift b) (Syn.shift a) := by
    simpa only [Fm.shift,Syn.shift,subst_le] using ht.shift
  simpa only [sampleOrder,Syn.shift,subst_productData] using
    pure_orders_at (var 0) (Syn.shift z) (Syn.shift B) (Syn.shift w) (Syn.shift D)
      (Syn.shift R) (Syn.shift a) (Syn.shift b) hs ts

/-- At the same time at least one, order between the signed real
coefficients gives order between their actual named powers. -/
theorem real_power_order (z B w D R a b : PTm n)
    (hz : Γ ⊢[PRAAx] source z R B a b) (hw : Γ ⊢[PRAAx] source w R D a b)
    (az : Γ ⊢[PRAAx] axis (coefficient z B)) (aw : Γ ⊢[PRAAx] axis (coefficient w D))
    (h : Γ ⊢[PRAAx] rationalLE (fstT (coefficient z B)) (fstT (coefficient w D))) (ht : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] realOrder powerF powerF (powerData z B a b) (powerData w D a b) := by
  let U := (R+one)*GaussianHarmonicLogarithmName.radius one a
  let X := productData z R B a b
  let Y := productData w R D a b
  have cZ := GaussianEulerIntegrandName.coefficient_bound z R B hz.andE₁.andE₁ hz.andE₁.andE₂
  have cW := GaussianEulerIntegrandName.coefficient_bound w R D hw.andE₁.andE₁ hw.andE₁.andE₂
  have iZ := GaussianEulerUpperPowerOrder.product_input (R+one) (coefficient z B) a b (.andI hz.andE₂ ht) cZ
  have iW := GaussianEulerUpperPowerOrder.product_input (R+one) (coefficient w D) a b (.andI hw.andE₂ ht) cW
  have order := GaussianSignedNameExponentialOrder.original_signed_name_order productF productF U X Y iZ iW
    (GaussianEulerUpperPowerOrder.product_real_samples (R+one) (coefficient z B) a b az)
    (GaussianEulerUpperPowerOrder.product_real_samples (R+one) (coefficient w D) a b aw)
    (pure_orders z B w D R a b h ht)
  have left := GaussianExponentialRadiusIndependence.independent_radii_proper productF powerExponentF U
    (powerRadius z B a b) X (powerExponentData z B a b) iZ
    (power_input z B a b (.andI hz.andE₁.andE₁ hz.andE₂)) (ref_cross z R B a b hz)
  have right := GaussianExponentialRadiusIndependence.independent_radii_proper productF powerExponentF U
    (powerRadius w D a b) Y (powerExponentData w D a b) iW
    (power_input w D a b (.andI hw.andE₁.andE₁ hw.andE₂)) (ref_cross w R D a b hw)
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _ (cross_symm _ _ _ _ left) right order

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderMellinSignedPowerOrder
