import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalHarmonicCharge
import IPRADerivations.Core.BinderTactics

/-! Quantitative center and pole charges on the literal mesh, with
separate terminal and coarse mesh errors. -/

set_option autoImplicit false
set_option maxHeartbeats 930000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalChargeComparison

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeMoment (harmonicSlope)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_congr radius_one)
open GaussianEulerIncompleteFactorialDenominator (scaled_radius)
open GaussianNameArithmetic (product_distance)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteGeometric (geometricSum)
open GaussianRationalHorner (ofGaussian_canonical positive_product qmul qmul_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale (naturalPoint natScale_as_product natScale_congr)
open GaussianRationalPowerAlgebra (commute_nested qmul_commutative)
open GaussianRationalReciprocal (bounded_product qone)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTravelScaling (inverse_radius)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open PrimeRemainderRationalChargeMass (charge_mass_errors gap_readback linearBody linearSum linear_body_at)
open PrimeRemainderRationalHarmonicCharge (harmonic_infinite_against_inverse)
open PrimeRemainderZerothChargeBounds (harmonic_slope_payment)
open SignedGammaGeometricPowerSeries (powerSeries power_series_row)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original constant column uses the geometric sum on its actual
mesh base and horizon. -/
theorem constant_power_series (z N x : PTm n) :
    Γ ⊢[PRAAx] powerSeries (one : PTm 2) N x z ≐ geometricSum z N := by
  unfold powerSeries geometricSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hi] using [GaussianRationalFiniteSum.termsEqual]
  let i : PTm (n+1) := var 0
  let X := Syn.shift x
  let Z := Syn.shift z
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have read := power_series_row (Γ := Δ) (one : PTm 2) i X Z
  simp only [inst2,one,PTm.subst_succ,PTm.subst_zero] at read
  have onePoint : Δ ⊢[PRAAx] radiusPoint one one ≐ qone := radius_one
  have h := (qmul_congr onePoint (.eqRefl (GaussianRationalReciprocal.power Z i))).eqTrans
    ((qmul_commutative qone _).eqTrans
      (qmul_one_right _ (GaussianRationalReciprocal.power_canonical Z i)))
  simpa only [Δ,i,X,Z,Syn.shift,inst2,PTm.subst_succ,PTm.subst_zero,GaussianRationalFiniteGeometric.body_at]
    using read.eqTrans h

private theorem natural_radius (i : PTm n) : Γ ⊢[PRAAx] naturalPoint i ≐ radiusPoint i one := by
  have hn : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (naturalPoint i) := ofGaussian_canonical _ _ (le_refl _)
  exact ((natScale_as_product i qone).eqTrans (qmul_one_right _ hn)).eqSymm.eqTrans
    ((natScale_congr (.eqRefl i) (radius_one (Γ := Γ) (n := n)).eqSymm).eqTrans
      ((scaled_radius i one one (le_refl one)).eqTrans (radius_congr (Common.mul_one_right i) (.eqRefl one))))

/-- The original index column uses the first finite geometric moment
with no loss of its last included index. -/
theorem linear_power_series (z N x : PTm n) :
    Γ ⊢[PRAAx] powerSeries (var 0 : PTm 2) N x z ≐ linearSum z N := by
  unfold powerSeries linearSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [hi] using [GaussianRationalFiniteSum.termsEqual]
  let i : PTm (n+1) := var 0
  let X := Syn.shift x
  let Z := Syn.shift z
  let Δ := lt i (Syn.shift N) :: Γ.map Fm.shift
  have read := power_series_row (Γ := Δ) (var 0 : PTm 2) i X Z
  have h := (qmul_congr (natural_radius (Γ := Δ) i).eqSymm (.eqRefl (GaussianRationalReciprocal.power Z i))).eqTrans
    (natScale_as_product i (GaussianRationalReciprocal.power Z i)).eqSymm
  simpa only [Δ,i,X,Z,Syn.shift,inst2,Syn.subst_var,Matrix.cons_val_zero,linear_body_at] using read.eqTrans h

def inverseMass (A S U V : PTm n) : PTm n :=
  qmul (radiusPoint A (succ S)) (radiusPoint V (monus V U))

/-- The exact inverse mass is bounded by the cubic scale at all proper nodes. -/
theorem inverse_mass_bound (A S U V : PTm n)
    (huv : Γ ⊢[PRAAx] lt U V) (gap : Γ ⊢[PRAAx] le V (succ S*monus V U)) :
    Γ ⊢[PRAAx] bounded (inverseMass A S U V) A one := by
  let B := succ S
  let G := monus V U
  let R := radiusPoint A B
  let W := radiusPoint V G
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  have hG : Γ ⊢[PRAAx] le one G := Common.one_le_monus_of_lt U V huv
  have hW : Γ ⊢[PRAAx] bounded W B one :=
    bounded_radius_mono _ _ _ _ _ hG (le_refl one)
      (le_congr (Common.mul_one_right V).eqSymm (.eqRefl _) gap) (radius_bounded V G hG)
  exact bounded_radius_mono _ _ _ _ _ (positive_product _ _ hB (le_refl one)) (le_refl one)
    (le_of_eq_add (d := zero) (by ipra_ring))
    (bounded_product _ _ _ _ _ _ hB (le_refl one) (radius_bounded A B hB) hW)

private theorem inverse_mass_cancels (A S U V y : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (hy : Γ ⊢[PRAAx] GaussianRationalHorner.canonical y) :
    Γ ⊢[PRAAx] qmul (inverseMass A S U V) (qmul (qsub qone (radiusPoint U V)) y) ≐
      qmul (radiusPoint A (succ S)) y := by
  let G := monus V U
  let X := qsub qone (radiusPoint U V)
  let R := radiusPoint A (succ S)
  let W := radiusPoint V G
  have hG : Γ ⊢[PRAAx] le one G := Common.one_le_monus_of_lt U V huv
  have hWX : Γ ⊢[PRAAx] qmul W X ≐ qone :=
    (qmul_congr (.eqRefl W) (gap_readback U V hV (le_of_lt huv))).eqTrans (inverse_radius G V hG hV)
  exact (qmul_associative R W (qmul X y)).eqTrans (qmul_congr (.eqRefl R) (qmul_roundtrip W X y hWX hy))

/-- Multiplying the literal geometric center by the fixed model
normalization replaces its finite geometric sum by the exact node inverse mass. -/
theorem center_terminal_error (A S U V N r C M : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (gap : Γ ⊢[PRAAx] le V (succ S*monus V U)) (hN : Γ ⊢[PRAAx] le (S*r) N)
    (hC : Γ ⊢[PRAAx] bounded C M one) :
    let z := radiusPoint U V
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint A (succ S)) (qmul C (geometricSum z N)))
      (qmul C (inverseMass A S U V)) (M*A) (unit r) := by
  intro z
  let R := radiusPoint A (succ S)
  let X := qsub qone z
  let W := inverseMass A S U V
  let H := geometricSum z N
  let D := unit r
  have hD : Γ ⊢[PRAAx] le one D := unit_positive r
  have hW : Γ ⊢[PRAAx] bounded W A one := inverse_mass_bound A S U V huv gap
  have near := (charge_mass_errors U V S N r hV hS huv gap hN).andE₁
  have mass : Γ ⊢[PRAAx] distanceBounded (qmul R H) W A D :=
    distance_congr (inverse_mass_cancels A S U V H hV huv (GaussianRationalFiniteSum.sum_canonical _ _ _))
      (qmul_one_right W (qmul_canonical _ _)) (Common.mul_one_right A) (.eqRefl D) (distance_mul_left_one hD hW near)
  exact distance_congr (commute_nested C R H) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hD hC mass)

/-- Replacing the literal linear sum by its infinite geometric value
preserves the fixed normalization and pays the actual harmonic size. -/
theorem harmonic_terminal_error (a S U V N r M L : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*succ S) L)
    (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (gap : Γ ⊢[PRAAx] le V (succ S*monus V U)) (hN : Γ ⊢[PRAAx] le (S*r) N) :
    let A := pw a (num 3)
    let z := radiusPoint U V
    let H := radiusPoint (harmonicSlope a S M L) (fact L)
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint A (succ S)) (qmul H (linearSum z N)))
      (qmul (inverseMass A S U V) (qmul H (qmul z (radiusPoint V (monus V U)))))
      (A*(A*(succ S+N))) (S*unit r) := by
  intro A z H
  let R := radiusPoint A (succ S)
  let X := qsub qone z
  let W := inverseMass A S U V
  let T := linearSum z N
  let D := unit r
  have hD : Γ ⊢[PRAAx] le one D := unit_positive r
  have hW := inverse_mass_bound A S U V huv gap
  have near := (charge_mass_errors U V S N r hV hS huv gap hN).andE₂
  have hH := (harmonic_slope_payment a S M L hS hM hL).andE₁
  have finite := distance_mul_left hS hD hH near
  have scaled := distance_mul_left_one (positive_product _ _ hS hD) hW finite
  have lhs : Γ ⊢[PRAAx] qmul W (qmul H (qmul X T)) ≐ qmul R (qmul H T) :=
    (qmul_congr (.eqRefl W) (commute_nested H X T)).eqTrans
      (inverse_mass_cancels A S U V (qmul H T) hV huv (qmul_canonical _ _))
  exact distance_congr lhs (.eqRefl _) (.eqRefl _) (.eqRefl _) scaled

/-- The original infinite harmonic charge after the fixed model
normalization is the square of the same physical inverse rate up to the coarse error. -/
theorem harmonic_infinite_error (a S U V M L E R : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hM : Γ ⊢[PRAAx] le one M) (hL : Γ ⊢[PRAAx] le (M*succ S) L)
    (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (gap : Γ ⊢[PRAAx] le V (succ S*monus V U))
    (near : Γ ⊢[PRAAx] distanceBounded (inverseMass (pw a (num 3)) S U V) R E S)
    (hR : Γ ⊢[PRAAx] bounded R (pw a (num 3)) one) :
    let A := pw a (num 3)
    let z := radiusPoint U V
    let H := radiusPoint (harmonicSlope a S M L) (fact L)
    Γ ⊢[PRAAx] distanceBounded (qmul (inverseMass A S U V) (qmul H (qmul z (radiusPoint V (monus V U)))))
      (qmul R R) ((num 3*A+E)*A+A*E) S := by
  intro A z H
  let W := inverseMass A S U V
  let B := qmul H (qmul z (radiusPoint V (monus V U)))
  have hW := inverse_mass_bound A S U V huv gap
  have close : Γ ⊢[PRAAx] distanceBounded B W (num 3*A) S :=
    harmonic_infinite_against_inverse a S M L U V hS hM hL hV huv gap
  have paid := product_distance B R W R (num 3*A+E) E S A A hS
    (distance_triangle_same _ _ _ _ _ _ hS close near) near hW hR
  exact distance_congr (qmul_commutative B W) (.eqRefl _) (.eqRefl _) (.eqRefl _) paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalChargeComparison
