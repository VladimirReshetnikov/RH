import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianApproximateComparison

/-! # A relative bound from a nearby value

An upper bound of twice the squared reference norm gives a
factor of 3/2 for the magnitude. This leaves a further half of
the reference magnitude for sampling error. -/

set_option autoImplicit false
set_option maxHeartbeats 1490000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianFiniteSumSquaredNorm (squared_norm_nonnegative)
open GaussianRationalHorner (qadd qzero)
open GaussianRationalMetric (qsub qnormSq distanceBounded squaredTolerance)
open GaussianRationalProductWitness (qnormSq_congr)
open GaussianRationalRelativeTwoTerm (relative_add norm_recode)
open RationalAlgebra (multiply_add multiply_monotone_right multiply_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add multiply_monotone)
open RationalRepresentationOrder (nonneg_num_of_rationalLE_zero)
open RationalSignedInteger (natCode_nonnegative natCode_order)

variable {n : ℕ} {Γ : List (Fm PTm n)} {v w y B T : PTm n}

theorem three_halves (h : Γ ⊢[PRAAx] rationalLE (qnormSq v) (add (qnormSq y) (qnormSq y))) :
    Γ ⊢[PRAAx] relative v (num 3) two y := by
  have a := multiply_monotone _ _ _ (natCode_nonnegative (two*two)) h
  have eight : Γ ⊢[PRAAx] le (two*two+two*two) (num 3*num 3) := by ipra_le 1
  have e := (multiply_add (Γ := Γ) _ (qnormSq y) (qnormSq y)).eqTrans
    (double_scale (two*two) (qnormSq y))
  exact transitive (rationalLE_congr (.eqRefl _) e a)
    (multiply_monotone_right _ _ _ (nonneg_num_of_rationalLE_zero (squared_norm_nonnegative y))
      (natCode_order _ _ eight))

private theorem add_back (v w : PTm n) :
    Γ ⊢[PRAAx] qadd v (qsub w v) ≐ qadd qzero w := by ipra_gauss_eq

theorem twice_of_nearby (ht : Γ ⊢[PRAAx] le one T)
    (hy : Γ ⊢[PRAAx] rationalLE (squaredTolerance B T) (qnormSq y))
    (hv : Γ ⊢[PRAAx] rationalLE (qnormSq v) (add (qnormSq y) (qnormSq y)))
    (near : Γ ⊢[PRAAx] distanceBounded w v B (two*T)) :
    Γ ⊢[PRAAx] relative w two one y := by
  have err := relative_of_absolute (W := one) ht Common.one_le_two
    (GaussianRationalReciprocal.bound_congr (.eqRefl (qsub w v)) (one_mul B).eqSymm
      (.eqRefl _) near) hy
  have a := relative_add _ _ _ _ _ _ (three_halves hv) err
  have h : Γ ⊢[PRAAx] relative w (num 3+one) two y :=
    rationalLE_congr (multiply_congr (.eqRefl _)
      ((qnormSq_congr (add_back _ _)).eqTrans (norm_recode _))) (.eqRefl _) a
  apply of_cleared
  apply RationalValueBounds.positive_cancel (Common.one_le_mul _ _ Common.one_le_two Common.one_le_two)
  exact le_congr (by ipra_ring) (by ipra_ring) (to_cleared _ _ _ _ h)

#print axioms three_halves
#print axioms twice_of_nearby

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
