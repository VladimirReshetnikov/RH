import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRationalTerminal
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference

/-! Constant and linear charges at the arbitrary rational base of an
original geometric mesh node. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalChargeMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded radius_congr radius_represents)
open GaussianNameArithmetic (sum_difference_cancel_right)
open GaussianNamedDifference (difference_distance)
open GaussianRationalCoefficientScaling (qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFiniteGeometric (geometricSum finite)
open GaussianRationalFiniteSum (sum sum_canonical)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalHorner (canonical_unique ofGaussian_canonical qadd qmul qmul_canonical qzero represents_congr)
open GaussianRootAlgebra (equal_of_values re_scale im_scale re_one im_one)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalNaturalScale
  (naturalPoint natural_point_represents natScale natScale_add natScale_congr natScale_product natScale_sub natScale_zero natScale_one_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr power power_canonical power_succ qone)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalRoundedPower (distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qadd_congr qadd_sub_cancel qmul_congr qmul_zero_right qsub_congr qone_canonical)
open GaussianRationalTravelScaling (diagonal_point inverse_radius)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianReconstructionRoots (difference_chain)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same)
open PrimeRemainderRationalTerminal (terminal_power_of_gap)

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


private theorem natural_radius (N : PTm n) : Γ ⊢[PRAAx] naturalPoint N ≐ radiusPoint N one := by
  have eq : Γ ⊢[PRAAx] GaussianRootAlgebra.equal
      (ComplexLogarithmRemainder.scale N ComplexLogarithmRemainder.oneCode) (radiusNumerator N) := by
    apply equal_of_values
    all_goals
      simp only [radiusNumerator,re_scale,im_scale,re_one,im_one,
        ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat]
      try ipra_simps
      ring
  exact canonical_unique _ _ _ one (ofGaussian_canonical _ _ (le_refl _))
    (ofGaussian_canonical _ _ (le_refl _)) (le_refl _)
    (represents_congr (.eqRefl _) eq (.eqRefl _) (natural_point_represents N)) (radius_represents N one (le_refl _))

/-- The gap of a proper rational base as an exact natural fraction. -/
theorem gap_readback (U V : PTm n) (hV : Γ ⊢[PRAAx] le one V) (huv : Γ ⊢[PRAAx] le U V) :
    Γ ⊢[PRAAx] qsub qone (radiusPoint U V) ≐ radiusPoint (monus V U) V := by
  let z := radiusPoint U V
  let e := radiusPoint (monus V U) V
  have sum := (radius_add_same U (monus V U) V hV).eqTrans
    ((radius_congr (eq_add_of_le huv).eqSymm (.eqRefl V)).eqTrans (diagonal_point V hV))
  exact (qsub_congr sum.eqSymm (.eqRefl z)).eqTrans (qadd_sub_cancel z e (ofGaussian_canonical _ _ hV))

/-- The terminal loss on both original geometric charges is controlled by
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
  let e := monus V U
  have hR : Γ ⊢[PRAAx] le one R := unit_positive r
  have hz : Γ ⊢[PRAAx] bounded z one one :=
    bounded_radius_mono _ _ _ _ _ hV (le_refl one)
      (le_congr (Common.mul_one_right U).eqSymm (one_mul V).eqSymm (le_of_lt huv)) (radius_bounded U V hV)
  have he : Γ ⊢[PRAAx] le one e := Common.one_le_monus_of_lt U V huv
  have hInv : Γ ⊢[PRAAx] bounded inv (succ B) one :=
    bounded_radius_mono _ _ _ _ _ he (le_refl one)
      (le_congr (Common.mul_one_right V).eqSymm (.eqRefl _) hgap) (radius_bounded V e he)
  have exactInv : Γ ⊢[PRAAx] qmul inv g ≐ qone :=
    (qmul_congr (.eqRefl inv) (gap_readback U V hV (le_of_lt huv))).eqTrans (inverse_radius e V he hV)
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
  have natBound : Γ ⊢[PRAAx] bounded (naturalPoint N) N one :=
    bound_congr (natural_radius N).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded N one (le_refl one))
  have second : Γ ⊢[PRAAx] distanceBounded (natScale N P) qzero N R :=
    distance_congr (GaussianRationalNaturalScale.natScale_as_product N P).eqSymm
      (qmul_zero_right _) (Common.mul_one_right N) (.eqRefl _) (distance_mul_left_one hR natBound endNear)
  have target := qsub_zero_right (Γ := Γ) (qmul z inv) (qmul_canonical _ _)
  exact .andI base (distance_congr (linear_boundary z N).eqSymm target (.eqRefl _) (.eqRefl _)
    (difference_distance (qmul z S) (qmul z inv) (natScale N P) qzero (succ B) N R hR first second))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderRationalChargeMass
