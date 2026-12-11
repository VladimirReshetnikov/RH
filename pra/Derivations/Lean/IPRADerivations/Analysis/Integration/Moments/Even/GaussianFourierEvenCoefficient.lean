import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.Integration.Moments.Even.GaussianEvenMomentWholeLineValue
import IPRADerivations.Analysis.Exponential.Polynomials.GaussianRationalPolynomialExponential

/-! The even Taylor coefficients of the Gaussian Fourier kernel after
integration against the exact unit Gaussian moments. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFourierEvenCoefficient

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCompactRiemannName (fraction_congr)
open GaussianCompactRiemannSplit (fraction_cancel)
open GaussianDominantPairAlgebra (radius_congr radius_power)
open GaussianEulerDampedTimeRate (fraction_product)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianGammaHalfRisingFactorial (factorialValue subst_factorialValue)
open GaussianPositiveRationalLogarithm (fraction subst_fraction)
open GaussianRationalFiniteSum (sum multiplyBody multiply_body_at sum_multiply)
open GaussianRationalHorner (qmul subst_qmul positive_product)
open GaussianRationalPolynomialExponential (scalarBody scalar_body_at inverseFactorial factorial_positive)
open GaussianRationalPowerAlgebra (power_composition power_product qmul_commutative)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def quarter : PTm n := fraction one (two*two)

def transformedInput (z : PTm n) : PTm n := qmul quarter (power z two)

ipra_subst quarter [subst_fraction]
ipra_subst transformedInput

private theorem quarter_power (j : PTm n) :
    Γ ⊢[PRAAx] power quarter j ≐ fraction one (unit j*unit j) := by
  have h4 := positive_product (Γ := Γ) (two : PTm n) two Common.one_le_two Common.one_le_two
  have hU := positive_product (Γ := Γ) (unit j) (unit j) (unit_positive j) (unit_positive j)
  have hp : Γ ⊢[PRAAx] power quarter j ≐ power (GaussianDominantPairAlgebra.radiusPoint one (two*two)) j := by
    unfold quarter
    ipra_congr (power (var 0) (var 1) : PTm 2) with [fraction_is_radius_point one _ h4, .eqRefl j]
  exact hp.eqTrans ((radius_power one (two*two) j h4).eqTrans
    ((radius_congr (GaussianPolynomialPerturbation.one_power j) (pw_mul_bases two two j)).eqTrans
      (fraction_is_radius_point one _ hU).eqSymm))

theorem inverse_factorial_fraction (j : PTm n) :
    Γ ⊢[PRAAx] inverseFactorial j ≐ fraction one (fact j) := by
  apply GaussianGammaFiniteValueProperness.fraction_equal _ _ _ (factorial_positive j)
  apply GaussianRootAlgebra.equal_of_values <;>
    simp only [GaussianRootAlgebra.re_scale, GaussianRootAlgebra.im_scale,
      GaussianRootAlgebra.re_one, GaussianRootAlgebra.im_one] <;> ipra_simps <;> ring

/-- Cancelling the degree `2*j` Taylor factorial against the unit
Gaussian moment gives the degree `j` coefficient times `4^(-j)`. -/
theorem moment_times_inverse_even_factorial (j : PTm n) :
    Γ ⊢[PRAAx] qmul (inverseFactorial (two*j)) (factorialValue j) ≐
      qmul (inverseFactorial j) (power quarter j) := by
  let E := fact (two*j)
  let F := fact j
  let U := unit j*unit j
  have hE := factorial_positive (Γ := Γ) (two*j)
  have hF := factorial_positive (Γ := Γ) j
  have hU := positive_product (Γ := Γ) (unit j) (unit j) (unit_positive j) (unit_positive j)
  have numerator : Γ ⊢[PRAAx] qmul (inverseFactorial (two*j)) (factorialValue j) ≐ fraction one (U*F) :=
    (qmul_congr (inverse_factorial_fraction (two*j)) (.eqRefl _)).eqTrans
      ((fraction_product one E E (U*F) hE (positive_product _ _ hU hF)).eqTrans
        ((fraction_congr _ _ _ _ (mul_comm one E) (.eqRefl _)).eqTrans (fraction_cancel E one (U*F) hE (positive_product _ _ hU hF))))
  have denominator : Γ ⊢[PRAAx] qmul (inverseFactorial j) (power quarter j) ≐ fraction one (U*F) :=
    (qmul_congr (inverse_factorial_fraction j) (quarter_power j)).eqTrans
      ((fraction_product one F one U hF hU).eqTrans (fraction_congr _ _ _ _ (one_mul one) (mul_comm F U)))
  exact numerator.eqTrans denominator.eqSymm

/-- After factoring out the common square root of π, an integrated even
Gaussian Taylor row is exactly the corresponding row at `z²/4`. -/
theorem even_taylor_coefficient (z j : PTm n) :
    Γ ⊢[PRAAx] qmul (inst2 scalarBody (two*j) z) (factorialValue j) ≐
      inst2 scalarBody j (transformedInput z) := by
  rw [scalar_body_at, scalar_body_at]
  let a := inverseFactorial (two*j)
  let b := power z (two*j)
  let c := factorialValue j
  let d := inverseFactorial j
  let e := power quarter j
  have reorder : Γ ⊢[PRAAx] qmul (qmul a b) c ≐ qmul (qmul a c) b :=
    (qmul_associative a b c).eqTrans ((qmul_congr (.eqRefl a) (qmul_commutative b c)).eqTrans
      (qmul_associative a c b).eqSymm)
  have input : Γ ⊢[PRAAx] power (transformedInput z) j ≐ qmul e b :=
    (power_product quarter (power z two) j).eqTrans (qmul_congr (.eqRefl e) (power_composition z two j))
  exact reorder.eqTrans ((qmul_congr (moment_times_inverse_even_factorial j) (.eqRefl b)).eqTrans
    ((qmul_associative d e b).eqTrans (qmul_congr (.eqRefl d) input.eqSymm)))

/-- The factor read from the first data field is the common Gaussian
zeroth moment observation, with all even moments at that same clock. -/
def momentBody : PTm 2 :=
  let w := fstT (var 1)
  let z := sndT (var 1)
  let j := var 0
  qmul (inst2 scalarBody (two*j) z) (qmul (factorialValue j) w)

private theorem moment_row (z w j : PTm n) :
    Γ ⊢[PRAAx] inst2 momentBody j (pairT w z) ≐
      inst2 (multiplyBody scalarBody) j (pairT w (transformedInput z)) := by
  let t := pairT w z
  have read : inst2 momentBody j t =
      qmul (inst2 scalarBody (two*j) (sndT t)) (qmul (factorialValue j) (fstT t)) := by
    change Syn.subst ![j,t] (qmul (inst2 scalarBody (two*var 0) (sndT (var 1)))
      (qmul (factorialValue (var 0)) (fstT (var 1)))) = _
    simp only [subst_qmul, subst_inst2, subst_factorialValue, subst_fstT, subst_sndT, PTm.subst_mul,
      ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero, Syn.subst_var,
      Matrix.cons_val_zero, Matrix.cons_val_one, two, one]
  change Γ ⊢[PRAAx] inst2 momentBody j t ≐ _
  rw [read]
  have a := congrInst2 (Γ := Γ) scalarBody (.eqRefl (two*j)) (snd_pair w z)
  have b := qmul_congr (.eqRefl (factorialValue j)) (fst_pair (Γ := Γ) w z)
  let T := inst2 scalarBody (two*j) z
  let M := factorialValue j
  exact (qmul_congr a b).eqTrans ((qmul_associative T M w).eqSymm.eqTrans
    ((qmul_commutative (qmul T M) w).eqTrans
      ((qmul_congr (.eqRefl w) (even_taylor_coefficient z j)).eqTrans
        (multiply_body_at scalarBody w j (transformedInput z)).eqSymm)))

/-- Collect the integrated even Taylor rows and factor out the common
Gaussian moment observation before taking any analytic limit. -/
theorem even_taylor_moment_sum (z w N : PTm n) :
    Γ ⊢[PRAAx] sum momentBody N (pairT w z) ≐ qmul w (sum scalarBody N (transformedInput z)) := by
  refine (GaussianRationalFiniteSum.sum_congr_bounded momentBody (multiplyBody scalarBody) N
    (pairT w z) (pairT w (transformedInput z)) ?_).eqTrans
      (sum_multiply scalarBody w N (transformedInput z))
  ipra_enter [_live] using [subst_pairT, subst_transformedInput]
  exact moment_row (Syn.shift z) (Syn.shift w) (var 0)

#print axioms even_taylor_moment_sum
#print axioms even_taylor_coefficient

end LeanProofs.IPRA.Analysis.GaussianFourierEvenCoefficient
