import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiMoments

/-! # Whole-matrix Jacobi potential gain at a complex pivot

Select the larger squared component of the pairing and rotate the
two columns. The total squared norm is preserved. The potential gains
at least the square of the selected component, hence more than 1/Q²
whenever the squared norm of the complex pairing exceeds 2/Q². -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open GaussianMatrixEnergy (column total)
open GaussianRationalMetric (qnormSq squaredTolerance)
open GaussianRationalRelativeNormAlgebra (tolerance_nonneg)
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalEq rationalLE transitive)
open RationalArithmetic (add)
open RationalDivision (positive subtract)
open RationalJacobi (twice pivot_positive strict_gain)
open RationalScalarRing

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k i j t Q : PTm n}

theorem orient_pair (T m : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] pairSpread (orient T m k i j) m i j ≐ pairSpread T m i j := by
  have a := orient_column T m i j hi
  have b := orient_column T m i j hj
  exact add_congr (multiply_congr a a) (multiply_congr b b)

theorem rotate_gain (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (hp : Γ ⊢[PRAAx] positive (RationalJacobi.sq (pivotValue T m k i j))) :
    let V := rotate T m k i j
    let p := pivotValue T m k i j
    Γ ⊢[PRAAx] rationalEq (total V m k) (total T m k) ⋏
      rationalLE (RationalJacobi.sq (twice (cross V m i j))) (RationalJacobi.sq p) ⋏
      rationalLE (add (potential T m k) (RationalJacobi.sq p)) (potential V m k) := by
  have pair := update_gain (T := orient T m k i j) (m := m) hi hj hne hp
  refine .andI (derive ?_) (.andI pair.andE₂.andE₁ (deriveLE ?_))
  · have d := sound (total_difference T m hi hj hne)
    have e := sound pair.andE₁
    ipra_scalar_norm [rotate] at d e ⊢
    rw [exactEq (orient_column T m i j hi),exactEq (orient_column T m i j hj)] at e
    linear_combination d + e
  · have d := sound (potential_difference T m hi hj hne)
    have e := nonnegDiff pair.andE₂.andE₂
    ipra_scalar_norm [rotate,pivotValue] at d e ⊢
    rw [exactEq (orient_pair T m hi hj)] at e
    convert e using 1
    linear_combination d

theorem rotate_increment_of_pivot (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) (hq : Γ ⊢[PRAAx] le one Q)
    (large : Γ ⊢[PRAAx] neg (rationalLE (RationalJacobi.sq (pivotValue T m k i j)) (squaredTolerance one Q))) :
    let V := rotate T m k i j
    Γ ⊢[PRAAx] rationalEq (total V m k) (total T m k) ⋏
      positive (subtract (potential V m k) (add (potential T m k) (squaredTolerance one Q))) := by
  have step := rotate_gain hi hj hne (pivot_positive (tolerance_nonneg one hq) large)
  exact .andI step.andE₁ (strict_gain step.andE₂.andE₂ large)

theorem pivot_large_of_component (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j))
    (large : Γ ⊢[PRAAx] neg (rationalLE (RationalJacobi.sq (cross T m i j)) t ⋏
      rationalLE (RationalJacobi.sq (imagCross T m i j)) t)) :
    Γ ⊢[PRAAx] neg (rationalLE (RationalJacobi.sq (pivotValue T m k i j)) t) := by
  have h := pivot_bounds T m hi hj hne
  exact .impI (large.wk.impE (.andI (transitive h.andE₁.wk Prf.hyp0) (transitive h.andE₂.wk Prf.hyp0)))

theorem rotate_increment (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) (hq : Γ ⊢[PRAAx] le one Q)
    (large : Γ ⊢[PRAAx] neg (rationalLE (qnormSq (pairing T m i j)) (twice (squaredTolerance one Q)))) :
    let V := rotate T m k i j
    Γ ⊢[PRAAx] rationalEq (total V m k) (total T m k) ⋏
      positive (subtract (potential V m k) (add (potential T m k) (squaredTolerance one Q))) :=
  rotate_increment_of_pivot hi hj hne hq (pivot_large hi hj hne large)

#print axioms orient_pair
#print axioms rotate_gain
#print axioms rotate_increment_of_pivot
#print axioms pivot_large_of_component
#print axioms rotate_increment

end LeanProofs.IPRA.Analysis.GaussianJacobi
