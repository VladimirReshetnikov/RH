import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusBounds
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianGeometricPowerDecay
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianRationalGeometricGap
import IPRADerivations.Analysis.Geometry.GeometricBounds.GaussianNaturalPowerSeries
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference

/-! Zeroth and first moments of finite geometric sums. A lower bound on
the gap of a rational ratio controls the two terminal errors. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.GaussianGeometricMoments

open_ipra
open GeometricPowerDecay (terminal_power_of_gap)
open GaussianNaturalPowerSeries (powerSeries power_series_row)
open GaussianRadiusBounds (unit_radius)
open GaussianRationalGeometricGap (gap_inverse_bound gap_inverse_product)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianNamedDifference (difference_distance)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteGeometric (geometricSum finite)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalHorner (ofGaussian_canonical qadd qmul qmul_canonical qzero positive_product)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalNaturalScale
  (natScale natScale_add natScale_congr natScale_product natScale_sub natScale_zero natScale_one_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative commute_nested)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr power power_canonical power_succ qone bounded_product_one_right)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference distance_mul_left)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right qsub_congr qone_canonical)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianReconstructionRoots (difference_chain)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearBody : PTm 2 := natScale (var 0) (power (var 1) (var 0))
def linearSum (z N : PTm n) : PTm n := sum linearBody N z

ipra_subst linearSum

@[simp] theorem linear_body_at (z j : PTm n) : inst2 linearBody j z = natScale j (power z j) := by
  simp only [linearBody,inst2,GaussianRationalNaturalScale.subst_natScale,GaussianRationalReciprocal.subst_power,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

private def linearLaw (z N : PTm n) : Fm PTm n :=
  qmul (qsub qone z) (linearSum z N) ≐ qsub (qmul z (geometricSum z N)) (natScale N (power z N))

ipra_subst linearLaw

private theorem linear_zero (z : PTm n) :
    Γ ⊢[PRAAx] linearLaw z zero := by
  have lhs : Γ ⊢[PRAAx] qmul (qsub qone z) (linearSum z zero) ≐ qzero :=
    (qmul_congr (.eqRefl _) (GaussianRationalFiniteSum.sum_zero linearBody z)).eqTrans (qmul_zero_right _)
  have rhs : Γ ⊢[PRAAx] qsub (qmul z (geometricSum z zero)) (natScale zero (power z zero)) ≐ qzero :=
    (qsub_congr ((qmul_congr (.eqRefl z)
      (GaussianRationalFiniteSum.sum_zero GaussianRationalFiniteGeometric.body z)).eqTrans (qmul_zero_right _))
      (natScale_zero (power z zero))).eqTrans (GaussianCoefficientNormOrder.qsub_self qzero)
  exact lhs.eqTrans rhs.eqSymm

private theorem linear_step (z N : PTm n) (ih : Γ ⊢[PRAAx] linearLaw z N) :
    Γ ⊢[PRAAx] linearLaw z (succ N) := by
  let A := qmul z (geometricSum z N)
  let P := power z N
  let T := power z (succ N)
  let G := qsub qone z
  have readLin : Γ ⊢[PRAAx] linearSum z (succ N) ≐ qadd (linearSum z N) (natScale N P) := by
    simpa only [linearSum,linear_body_at] using GaussianRationalFiniteSum.sum_succ (Γ := Γ) linearBody N z
  have readConst : Γ ⊢[PRAAx] geometricSum z (succ N) ≐ qadd (geometricSum z N) P := by
    simpa only [geometricSum,GaussianRationalFiniteGeometric.body_at] using
      GaussianRationalFiniteSum.sum_succ (Γ := Γ) GaussianRationalFiniteGeometric.body N z
  have point : Γ ⊢[PRAAx] qmul G P ≐ qsub P T :=
    (qmul_commutative G P).eqTrans ((multiplication_difference P qone z).eqSymm.eqTrans
      (qsub_congr (qmul_one_right P (power_canonical z N)) (power_succ z N).eqSymm))
  have scaled : Γ ⊢[PRAAx] qmul G (natScale N P) ≐ qsub (natScale N P) (natScale N T) :=
    (natScale_product N G P).eqTrans ((natScale_congr (.eqRefl N) point).eqTrans (natScale_sub N P T).eqSymm)
  have lhs : Γ ⊢[PRAAx] qmul G (linearSum z (succ N)) ≐ qsub A (natScale N T) :=
    (qmul_congr (.eqRefl G) readLin).eqTrans ((qmul_add _ _ _).eqTrans
      ((qadd_congr ih scaled).eqTrans (difference_chain A (natScale N P) (natScale N T))))
  have first := (qmul_congr (.eqRefl z) readConst).eqTrans ((qmul_add _ _ _).eqTrans
    (qadd_congr (.eqRefl A) ((qmul_commutative z P).eqTrans (power_succ z N).eqSymm)))
  have second : Γ ⊢[PRAAx] natScale (succ N) T ≐ qadd (natScale N T) T :=
    (natScale_congr (succ_eq_add_one N) (.eqRefl T)).eqTrans
    ((natScale_add N one T).eqTrans
      (qadd_congr (.eqRefl _) (natScale_one_canonical T (power_canonical z (succ N)))))
  exact lhs.eqTrans ((qsub_congr first second).eqTrans (sum_difference_cancel_right A (natScale N T) T)).eqSymm

/-- The exact first finite moment, with the same base and horizon as
its unweighted geometric mass. The endpoint is at the first omitted term. -/
theorem linear_boundary (z N : PTm n) :
    Γ ⊢[PRAAx] qmul (qsub qone z) (linearSum z N) ≐
      qsub (qmul z (geometricSum z N)) (natScale N (power z N)) := by
  have h : Γ ⊢[PRAAx] .all (linearLaw (Syn.shift z) (var 0)) := by
    ipra_qfind [subst_linearLaw]
    · exact linear_zero z
    · exact linear_step (Syn.shift z) (var 0) Prf.hyp0
  change Γ ⊢[PRAAx] linearLaw z N
  ipra_simpa_inst [subst_linearLaw] using h.allE N

/-- The terminal loss on the zeroth and first moments is controlled by
one coarse gap floor, independently of the exact node denominator. -/
theorem charge_mass_errors (U V B N r : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (hB : Γ ⊢[PRAAx] le one B) (huv : Γ ⊢[PRAAx] lt U V)
    (hgap : Γ ⊢[PRAAx] le V (succ B*monus V U)) (hN : Γ ⊢[PRAAx] le (B*r) N) :
    let z := radiusPoint U V
    let g := qsub qone z
    let inv := radiusPoint V (monus V U)
    Γ ⊢[PRAAx] distanceBounded (qmul g (geometricSum z N)) qone one (unit r) ⋏
      distanceBounded (qmul g (linearSum z N)) (qmul z inv) (succ B+N) (unit r) := by
  intro z g inv
  let R := unit r
  let S := geometricSum z N
  let P := power z N
  have hR : Γ ⊢[PRAAx] le one R := unit_positive r
  have hz := unit_radius U V hV (le_of_lt huv)
  have he := Common.one_le_monus_of_lt U V huv
  have hInv := gap_inverse_bound U V (succ B) huv hgap
  have exactInv := gap_inverse_product U V hV huv
  have endNorm : Γ ⊢[PRAAx] bounded P one R := terminal_power_of_gap U V B N r hV hB (le_of_lt huv) hgap hN
  have endNear : Γ ⊢[PRAAx] distanceBounded P qzero one R :=
    bound_congr (qsub_zero_right P (power_canonical z N)).eqSymm (.eqRefl _) (.eqRefl _) endNorm
  have base : Γ ⊢[PRAAx] distanceBounded (qmul g S) qone one R :=
    distance_congr (finite z N).eqSymm (qsub_zero_right qone qone_canonical) (zero_add one) (.eqRefl _)
      (difference_distance qone qone P qzero zero one R hR (distance_refl_zero _ _ hR) endNear)
  have plain : Γ ⊢[PRAAx] distanceBounded S inv (succ B) R :=
    distance_congr (qmul_roundtrip inv g S exactInv (sum_canonical _ _ _))
      (qmul_one_right inv (ofGaussian_canonical _ _ he)) (Common.mul_one_right (succ B)) (.eqRefl _)
      (distance_mul_left_one hR hInv base)
  have first : Γ ⊢[PRAAx] distanceBounded (qmul z S) (qmul z inv) (succ B) R :=
    distance_congr (.eqRefl _) (.eqRefl _) (one_mul _) (.eqRefl _) (distance_mul_left_one hR hz plain)
  have second : Γ ⊢[PRAAx] distanceBounded (natScale N P) qzero N R :=
    distance_congr (GaussianNaturalFraction.natScale_at_radius N P).eqSymm
      (qmul_zero_right _) (Common.mul_one_right N) (.eqRefl _) (distance_mul_left_one hR (radius_bounded N one (le_refl one)) endNear)
  have target := qsub_zero_right (Γ := Γ) (qmul z inv) (qmul_canonical _ _)
  exact .andI base (distance_congr (linear_boundary z N).eqSymm target (.eqRefl _) (.eqRefl _)
    (difference_distance (qmul z S) (qmul z inv) (natScale N P) qzero (succ B) N R hR first second))

/-- A finite series with constant coefficients one is the geometric sum. -/
theorem constant_power_series (z N x : PTm n) :
    Γ ⊢[PRAAx] powerSeries (one : PTm 2) N x z ≐ geometricSum z N := by
  unfold powerSeries geometricSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi] using [subst_pairT, GaussianRationalFiniteGeometric.body_at]
  let i : PTm (n+1) := var 0
  let Z := Syn.shift z
  refine (power_series_row (one : PTm 2) i (Syn.shift x) Z).eqTrans ?_
  simp only [inst2, one, PTm.subst_succ, PTm.subst_zero]
  exact (qmul_commutative qone (power Z i)).eqTrans (qmul_one_right _ (power_canonical Z i))

/-- The index coefficients give the first finite geometric moment. -/
theorem linear_power_series (z N x : PTm n) :
    Γ ⊢[PRAAx] powerSeries (var 0 : PTm 2) N x z ≐ linearSum z N := by
  unfold powerSeries linearSum
  apply GaussianRationalFiniteSum.sum_congr_bounded
  ipra_enter [_hi] using [subst_pairT, linear_body_at]
  let i : PTm (n+1) := var 0
  exact (power_series_row (var 0 : PTm 2) i (Syn.shift x) (Syn.shift z)).eqTrans
    (GaussianNaturalFraction.natScale_at_radius i (power (Syn.shift z) i)).eqSymm

def inverseMass (A S U V : PTm n) : PTm n :=
  qmul (radiusPoint A (succ S)) (radiusPoint V (monus V U))

/-- The scaled inverse gap is bounded by its numerator at every proper ratio. -/
theorem inverse_mass_bound (A S U V : PTm n)
    (huv : Γ ⊢[PRAAx] lt U V) (gap : Γ ⊢[PRAAx] le V (succ S*monus V U)) :
    Γ ⊢[PRAAx] bounded (inverseMass A S U V) A one := by
  let B := succ S
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_succ S
  exact bounded_radius_mono _ _ _ _ _ hB (le_refl one) (le_of_eq_add (d := zero) (by ipra_ring))
    (bounded_product_one_right hB (radius_bounded A B hB) (gap_inverse_bound U V B huv gap))

private theorem inverse_mass_cancels (A S U V y : PTm n)
    (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (hy : Γ ⊢[PRAAx] GaussianRationalHorner.canonical y) :
    Γ ⊢[PRAAx] qmul (inverseMass A S U V) (qmul (qsub qone (radiusPoint U V)) y) ≐
      qmul (radiusPoint A (succ S)) y := by
  let G := monus V U
  let X := qsub qone (radiusPoint U V)
  let R := radiusPoint A (succ S)
  let W := radiusPoint V G
  exact (qmul_associative R W (qmul X y)).eqTrans
    (qmul_congr (.eqRefl R) (qmul_roundtrip W X y (gap_inverse_product U V hV huv) hy))

/-- The scaled finite sum differs from its inverse-gap limit by a dyadic tail. -/
theorem center_terminal_error (A S U V N r C M : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (gap : Γ ⊢[PRAAx] le V (succ S*monus V U)) (hN : Γ ⊢[PRAAx] le (S*r) N)
    (hC : Γ ⊢[PRAAx] bounded C M one) :
    let z := radiusPoint U V
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint A (succ S)) (qmul C (geometricSum z N)))
      (qmul C (inverseMass A S U V)) (M*A) (unit r) := by
  intro z
  let R := radiusPoint A (succ S)
  let W := inverseMass A S U V
  let H := geometricSum z N
  let D := unit r
  have hD : Γ ⊢[PRAAx] le one D := unit_positive r
  have hW : Γ ⊢[PRAAx] bounded W A one := inverse_mass_bound A S U V huv gap
  have near := (charge_mass_errors U V S N r hV hS huv gap hN).andE₁
  have mass : Γ ⊢[PRAAx] distanceBounded (qmul R H) W A D :=
    distance_congr (inverse_mass_cancels A S U V H hV huv (sum_canonical _ _ _))
      (qmul_one_right W (qmul_canonical _ _)) (Common.mul_one_right A) (.eqRefl D) (distance_mul_left_one hD hW near)
  exact distance_congr (commute_nested C R H) (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hD hC mass)

/-- An arbitrary coefficient H with radius E/S scales the first-moment error. -/
theorem linear_terminal_error (A S U V N r H E : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] lt U V)
    (gap : Γ ⊢[PRAAx] le V (succ S*monus V U)) (hN : Γ ⊢[PRAAx] le (S*r) N)
    (hH : Γ ⊢[PRAAx] bounded H E S) :
    let z := radiusPoint U V
    Γ ⊢[PRAAx] distanceBounded (qmul (radiusPoint A (succ S)) (qmul H (linearSum z N)))
      (qmul (inverseMass A S U V) (qmul H (qmul z (radiusPoint V (monus V U)))))
      (A*(E*(succ S+N))) (S*unit r) := by
  intro z
  let R := radiusPoint A (succ S)
  let X := qsub qone z
  let W := inverseMass A S U V
  let T := linearSum z N
  let D := unit r
  have hD : Γ ⊢[PRAAx] le one D := unit_positive r
  have hW := inverse_mass_bound A S U V huv gap
  have near := (charge_mass_errors U V S N r hV hS huv gap hN).andE₂
  have finite := distance_mul_left hS hD hH near
  have scaled := distance_mul_left_one (positive_product _ _ hS hD) hW finite
  have lhs : Γ ⊢[PRAAx] qmul W (qmul H (qmul X T)) ≐ qmul R (qmul H T) :=
    (qmul_congr (.eqRefl W) (commute_nested H X T)).eqTrans
      (inverse_mass_cancels A S U V (qmul H T) hV huv (qmul_canonical _ _))
  exact distance_congr lhs (.eqRefl _) (.eqRefl _) (.eqRefl _) scaled

end LeanProofs.IPRA.Analysis.GaussianGeometricMoments
