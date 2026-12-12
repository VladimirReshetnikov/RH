import IPRADerivations.Analysis.Euler.PositiveAxis.PowerCharts.GaussianEulerPositivePowerChart
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianRealExponentialPositiveIncrement
import IPRADerivations.Analysis.Euler.PositiveAxis.UpperBounds.GaussianEulerUpperPowerOrder
import IPRADerivations.Analysis.Euler.PositiveAxis.GaussianEulerPositiveTimePowerProduct
import IPRADerivations.Analysis.Euler.Integration.Parameters.GaussianEulerPowerInputProperness
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalUpperRepresentation
import IPRADerivations.Analysis.Optimization.CubeInfimum.RationalCubeInfimumIntervals

/-!
# Genuine monotonicity of the actual positive rational power chart

A nonnegative ordered harmonic-log increment at the exact ratio of the
two positive rational times gives exponential order. The actual logarithm
product and original exponent properness identify the upper endpoint;
rounded logarithm observations are never assumed exactly monotone.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerPositivePowerChartOrder

open_ipra
open GaussianEulerPositivePowerChart (argument coefficient_exact)
open GaussianPositiveRationalLogarithm (fraction)
open GaussianEulerIntegrandName (powerF powerData powerExponentF powerExponentData powerRadius coefficient)
open GaussianRationalHorner (positive_product)
open GaussianNameArithmetic (addF addData)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans cross_to_diagonal)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianNamedPositiveExponentialOrder (positiveSamples realOrder real_order_at)
open GaussianEuclideanDistanceName (pointCN)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactLogarithmBounds (domain)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

abbrev logarithmF : PR 2 := GaussianHarmonicLogarithmName.nameF
abbrev inputF : PR 2 := GaussianBoundedConstantProductName.nameF logarithmF
def inputData (e f Q a b : PTm n) : PTm n :=
  GaussianBoundedConstantProductName.data Q (fraction e f) (GaussianHarmonicLogarithmName.data a b)
def source (e f d h Q S E T a b c v : PTm n) : Fm PTm n :=
  GaussianEulerPositivePowerChart.source e f d h Q S E T a b ⋏
    (domain c v E T ⋏ le (a*v) (b*c))
ipra_subst inputData
ipra_subst source

theorem fraction_positive (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) : Γ ⊢[PRAAx]
    GaussianPositiveRealArithmetic.positive (fraction a b) :=
  GaussianPositiveRealArithmetic.positive_congr (GaussianEulerDecayFactorBounds.fraction_is_radius_point a b hb).eqSymm
    (GaussianPositiveExponentialTermBound.actual_positive_fraction a b hb)

theorem coefficient_bound (e f Q : PTm n) (hf : Γ ⊢[PRAAx] le one f) (hQ : Γ ⊢[PRAAx] le e (Q*f)) : Γ ⊢[PRAAx]
    GaussianRationalMetric.bounded (fraction e f) Q one := GaussianEulerExponentCompactBounds.fraction_bound e f Q hf hQ

theorem input_regular (e f Q a b : PTm n) (hf : Γ ⊢[PRAAx] le one f) (hQ : Γ ⊢[PRAAx] le e (Q*f))
    (ht : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b) : Γ ⊢[PRAAx] pointCN inputF (inputData e f Q a b) :=
  GaussianBoundedConstantProductName.name_regular logarithmF Q (fraction e f) _
    (.andI (GaussianHarmonicLogarithmName.name_regular a b ht) (coefficient_bound e f Q hf hQ))

theorem input_real_samples (e f Q a b : PTm n) (hf : Γ ⊢[PRAAx] le one f) : Γ ⊢[PRAAx]
    realSamples inputF (inputData e f Q a b) :=
  GaussianEulerUpperPowerOrder.product_real_samples Q (fraction e f) a b
    (fraction_positive e f hf).andE₁

theorem input_positive_samples (e f Q a b : PTm n) (hf : Γ ⊢[PRAAx] le one f) (ht : Γ ⊢[PRAAx] le b a) : Γ ⊢[PRAAx]
    positiveSamples inputF (inputData e f Q a b) := by
  ipra_enter with [fs := hf, ts := ht] using [one]
  let p : PTm (n+1) := var 0; let s : PTm n → PTm (n+1) := Syn.shift
  simpa only [positiveSamples,s,Syn.shift,subst_inputData,inputData,GaussianBoundedConstantProductName.sample,
    GaussianBoundedConstantProductName.subst_data,GaussianPositiveRationalLogarithm.subst_fraction,GaussianHarmonicLogarithmName.subst_data,p] using
    GaussianPositiveRealArithmetic.positive_congr
      (GaussianBoundedConstantProductName.sample_at logarithmF p (s Q) (fraction (s e) (s f)) (GaussianHarmonicLogarithmName.data (s a) (s b))).eqSymm
      (GaussianPositiveRealArithmetic.positive_multiply (fraction (s e) (s f))
        (GaussianHarmonicLogarithmName.sample (GaussianBoundedConstantProductName.clock p (s Q)) (s a) (s b))
        (fraction_positive _ _ fs) (GaussianEulerUpperPowerCoefficients.harmonic_sample_nonnegative _ _ _ ts))

/-- The ordered input is identified with the ORIGINAL exponent program,
not just with an unspecified exponential having the desired value. -/
theorem input_cross (e f Q a b : PTm n) (hf : Γ ⊢[PRAAx] le one f) (hQ : Γ ⊢[PRAAx] le e (Q*f))
    (ht : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b) : Γ ⊢[PRAAx]
    crossEquivalent inputF powerExponentF (inputData e f Q a b) (powerExponentData (argument e f) f a b) :=
  cross_trans _ _ _ _ _ _
    (GaussianBoundedConstantProductName.ordinary_product_identity logarithmF Q (fraction e f) (GaussianHarmonicLogarithmName.data a b)
      (.andI (GaussianHarmonicLogarithmName.name_regular a b ht) (coefficient_bound e f Q hf hQ)))
    (GaussianGammaAdjacentCutoff.multiply_cross GaussianGammaCanonicalExponent.constantF GaussianGammaCanonicalExponent.constantF
      logarithmF GaussianPositiveRationalLogarithm.logF (fraction e f) (coefficient (argument e f) f)
      (GaussianHarmonicLogarithmName.data a b) (GaussianPositiveRationalLogarithm.data a b)
      (GaussianGammaCanonicalExponent.constant_regular _) (GaussianGammaCanonicalExponent.constant_regular _)
      (GaussianHarmonicLogarithmName.name_regular a b ht) (GaussianPositiveRationalLogarithm.name_regular a b ht)
      (GaussianSignedNameExponentialOrder.constant_equal_cross _ _ (coefficient_exact e f hf).eqSymm)
      (cross_symm _ _ _ _ (GaussianHarmonicLogarithmName.cross_original a b ht)))

/-- Exact rational time order gives a nonnegative ratio increment, while
all original left/right exponential clocks remain unchanged. -/
theorem original_power_order (e f Q a b c v : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (hQ : Γ ⊢[PRAAx] le e (Q*f)) (ht : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source a b)
    (hu : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source c v) (ho : Γ ⊢[PRAAx] le (a*v) (b*c)) : Γ ⊢[PRAAx]
    realOrder powerF powerF (powerData (argument e f) f a b) (powerData (argument e f) f c v) := by
  let r := b*c; let s := a*v; let X := inputData e f Q a b; let Y := inputData e f Q r s
  let Z := addData X Y; let H := addF inputF inputF
  let Rx := GaussianNameBounds.U inputF X; let Rz := GaussianNameBounds.U H Z
  have ratio : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source r s :=
    .andI (positive_product b c ht.andE₂ hu.andE₁) (positive_product a v ht.andE₁ hu.andE₂)
  have hx := input_regular e f Q a b hf hQ ht; have hy := input_regular e f Q r s hf hQ ratio
  have ix := GaussianGammaFiniteApproximantName.exponential_input inputF X hx
  have iz := GaussianGammaFiniteApproximantName.exponential_input H Z (GaussianNameArithmetic.add_fast inputF inputF X Y hx hy)
  have leftInner := input_cross e f Q a b hf hQ ht
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (cross_symm _ _ _ _ (GaussianExponentialRadiusIndependence.independent_radii_proper inputF powerExponentF Rx
      (powerRadius (argument e f) f a b) X (powerExponentData (argument e f) f a b)
      ix (GaussianEulerIntegrandName.power_input _ _ _ _ (.andI hf ht)) leftInner))
    (GaussianExponentialRadiusIndependence.independent_radii_proper H powerExponentF Rz
      (powerRadius (argument e f) f c v) Z (powerExponentData (argument e f) f c v)
      iz (GaussianEulerIntegrandName.power_input _ _ _ _ (.andI hf hu))
      (cross_trans _ _ _ _ _ _
        (GaussianNameArithmetic.add_equivalent inputF powerExponentF inputF powerExponentF X (powerExponentData (argument e f) f a b)
          Y (powerExponentData (argument e f) f r s) hx (GaussianEulerIntegrandName.power_exponent_regular _ _ _ _ (.andI hf ht))
          hy (GaussianEulerIntegrandName.power_exponent_regular _ _ _ _ (.andI hf ratio))
          (cross_to_diagonal _ _ _ _ leftInner) (cross_to_diagonal _ _ _ _ (input_cross e f Q r s hf hQ ratio)))
        (cross_trans _ _ _ _ _ _
          (GaussianEulerPositiveTimePowerProduct.power_exponent_product (argument e f) f a b r s (.andI hf (.andI ht ratio)))
          (GaussianEulerPowerInputProperness.exponent_proper (argument e f) f (a*r) (b*s) c v
            (GaussianHarmonicLogarithmProduct.product_source a b r s (.andI ht ratio)) hu (by dsimp only [r,s]; ipra_ring)))))
    (GaussianRealExponentialPositiveIncrement.exponential_order inputF inputF Rx Rz X Y ix hy iz
      (input_real_samples e f Q a b hf) (input_real_samples e f Q r s hf) (input_positive_samples e f Q r s hf ho))

/-- Exact positive rational scaling of a one-sided real observation error.
All four input scalar codes may be raw and use unrelated denominators. -/
theorem scale_upper (d h x y A B : PTm n) (hh : Γ ⊢[PRAAx] le one h)
    (ho : Γ ⊢[PRAAx] RationalValueBounds.upper (fstT x) (fstT y) A B) : Γ ⊢[PRAAx]
    RationalValueBounds.upper (fstT (GaussianRationalHorner.qmul (fraction d h) x))
      (fstT (GaussianRationalHorner.qmul (fraction d h) y)) (d*A) (h*B) := by
  let u := RationalSupMetric.numeratorOf (fstT x); let v := RationalSupMetric.numeratorOf (fstT y)
  let P := RationalSupMetric.denominatorOf (fstT x); let Qr := RationalSupMetric.denominatorOf (fstT y)
  have cr : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (fraction d h)) (ZT.ofNat d) h :=
    GaussianRationalHorner.scalar_congr (.eqRefl _) (ZT.derive (by
      simp only [GaussianRootAlgebra.re_scale,GaussianRootAlgebra.re_one,ZT.toZ_ofNat]; ring))
      (.eqRefl _) (GaussianRationalHorner.ofGaussian_represents _ _ hh).andE₁
  have xr := RationalRepresentations.represents_self (Γ := Γ) (fstT x)
  have yr := RationalRepresentations.represents_self (Γ := Γ) (fstT y)
  have realMul (z : PTm n) : Γ ⊢[PRAAx] fstT (GaussianRationalHorner.qmul (fraction d h) z) ≐
      RationalArithmetic.multiply (fstT (fraction d h)) (fstT z) :=
    (congrFst (GaussianRationalPowerAlgebra.qmul_commutative _ _)).eqTrans
      ((GaussianPositiveExponentialProduct.real_product z (fraction d h) (fraction_positive d h hh).andE₁).eqTrans
        (RationalAlgebra.multiply_commutative _ _))
  apply RationalCubeInfimumIntervals.upper_of_representations _ _ (ZT.ofNat d*u) (ZT.ofNat d*v) (h*P) (h*Qr) (d*A) (h*B)
    (positive_product _ _ hh (RationalArgmin.denominator_positive _))
    (positive_product _ _ hh (RationalArgmin.denominator_positive _))
    (GaussianRationalHorner.scalar_congr (realMul x).eqSymm (ZT.derive rfl) (.eqRefl _) (RationalRepresentations.represents_multiply _ _ _ _ _ _ cr xr))
    (GaussianRationalHorner.scalar_congr (realMul y).eqSymm (ZT.derive rfl) (.eqRefl _) (RationalRepresentations.represents_multiply _ _ _ _ _ _ cr yr))
  have bound := zle_toZ (RationalUpperRepresentation.upper_from_representations (fstT x) (fstT y) P Qr A B u v xr yr ho)
  apply zle_of_toZ (d*h*h*PTm.monus
    ((ZT.ofNat (B*P)*v+ZT.ofNat (A*P*Qr)).pos+(ZT.ofNat (B*Qr)*u).neg)
    ((ZT.ofNat (B*Qr)*u).pos+(ZT.ofNat (B*P)*v+ZT.ofNat (A*P*Qr)).neg))
  simp only [ZT.toZ_mul,ZT.toZ_sub,ZT.toZ_add,ZT.toZ_ofNat] at bound ⊢; ipra_simps; linear_combination 𝔞 d*𝔞 h*𝔞 h*bound

/-- The actual original charts are monotone at independent requested
observations, retaining only their own two dyadic allowances. -/
theorem original_observations (p q e f d h Q S E T a b c v : PTm n)
    (hs : Γ ⊢[PRAAx] source e f d h Q S E T a b c v) : Γ ⊢[PRAAx]
    RationalValueBounds.upper (fstT (ap2 GaussianEulerPositivePowerChart.nameF p (GaussianEulerPositivePowerChart.data e f d h S a b)))
      (fstT (ap2 GaussianEulerPositivePowerChart.nameF q (GaussianEulerPositivePowerChart.data e f d h S c v)))
      (unit p+unit q) (unit p*unit q) := by
  let u := GaussianEulerPositivePowerChart.clock p S; let w := GaussianEulerPositivePowerChart.clock q S
  let P := unit p; let Qr := unit q; let U := unit u; let V := unit w
  have hh := hs.andE₁.andE₁.andE₂.andE₁.andE₂; have scale := hs.andE₁.andE₁.andE₂.andE₂.andE₂.andE₂
  have bP : Γ ⊢[PRAAx] le (S*P) U := GaussianFastValueCut.query_budget S p
  have bQ : Γ ⊢[PRAAx] le (S*Qr) V := GaussianFastValueCut.query_budget S q
  exact RationalValueBounds.upper_congr
    (congrFst (GaussianEulerPositivePowerChart.sample_at p e f d h S a b)).eqSymm
    (congrFst (GaussianEulerPositivePowerChart.sample_at q e f d h S c v)).eqSymm (.eqRefl _) (.eqRefl _)
    (RationalValueBounds.upper_mono _ _ _ _ (P+Qr) (P*Qr)
      (positive_product _ _ hh (positive_product _ _ (unit_positive u) (unit_positive w)))
      (scale_upper d h _ _ (U+V) (U*V) hh (real_order_at _ _ _ _ u w
        (original_power_order e f Q a b c v hs.andE₁.andE₁.andE₁.andE₂ hs.andE₁.andE₁.andE₂.andE₂.andE₂.andE₁
          hs.andE₁.andE₂.andE₂.andE₁ hs.andE₂.andE₁.andE₁ hs.andE₂.andE₂)))
      (by ipra_le (𝔞 h*𝔞 V*𝔞 Qr)*sl bP+(𝔞 h*𝔞 U*𝔞 P)*sl bQ+(𝔞 P*𝔞 Qr*(𝔞 U+𝔞 V))*sl scale))

theorem actual_original_positive_power_chart_monotone_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 14
    (source (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) (var 9) (var 10) (var 11) (var 12) (var 13) ⟶
      RationalValueBounds.upper
        (fstT (ap2 GaussianEulerPositivePowerChart.nameF (var 0)
          (GaussianEulerPositivePowerChart.data (var 2) (var 3) (var 4) (var 5) (var 7) (var 10) (var 11))))
        (fstT (ap2 GaussianEulerPositivePowerChart.nameF (var 1)
          (GaussianEulerPositivePowerChart.data (var 2) (var 3) (var 4) (var 5) (var 7) (var 12) (var 13))))
        (unit (var 0)+unit (var 1)) (unit (var 0)*unit (var 1))) :=
  closeUniv 14 (.impI (original_observations _ _ _ _ _ _ _ _ _ _ _ _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianEulerPositivePowerChartOrder
