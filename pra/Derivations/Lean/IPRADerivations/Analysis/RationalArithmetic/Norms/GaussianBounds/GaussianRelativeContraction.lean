import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianUniformMeanNorm
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianRationalRelativeNormAlgebra

/-! # A strict squared contraction from a relative bound

A relative bound W/L with twice the square of W at most the
square of L cuts the squared norm by at least half. Only L must
be positive. The base point may be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1230000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra

open_ipra

open GaussianFiniteSumSquaredNorm (squared_norm_nonnegative)
open GaussianRationalMetric (qnormSq)
open RationalAlgebra (multiply_add multiply_commutative multiply_monotone_right multiply_congr
  add_congr)
open RationalArgmin (rationalLE rationalLE_congr transitive)
open RationalArithmetic (add multiply)
open RationalOrderLaws (rationalLE_add_nonneg cancel_positive_rationalLE)
open RationalRepresentationOrder (positive_natCode_of_pos nonneg_num_of_rationalLE_zero)
open RationalSignedInteger (natCode natCode_add natCode_order)

variable {n : ℕ} {Γ : List (Fm PTm n)} {u y W L : PTm n}

theorem double_scale (a v : PTm n) :
    Γ ⊢[PRAAx] add (multiply (natCode a) v) (multiply (natCode a) v) ≐
      multiply (natCode (a+a)) v := by
  have e := multiply_commutative (Γ := Γ) (natCode a) v
  exact ipra_chain [add_congr e e,← multiply_add v (natCode a) (natCode a),
    multiply_congr (.eqRefl v) (natCode_add a a),multiply_commutative v _]

theorem half_norm (hl : Γ ⊢[PRAAx] le one L) (hw : Γ ⊢[PRAAx] le (W*W + W*W) (L*L))
    (h : Γ ⊢[PRAAx] relative u W L y) :
    Γ ⊢[PRAAx] rationalLE (add (qnormSq u) (qnormSq u)) (qnormSq y) := by
  have room := multiply_monotone_right _ _ (qnormSq y)
    (nonneg_num_of_rationalLE_zero (squared_norm_nonnegative y)) (natCode_order _ _ hw)
  refine cancel_positive_rationalLE (positive_natCode_of_pos (Common.one_le_mul _ _ hl hl)) ?_
  exact transitive (rationalLE_congr (multiply_add _ _ _).eqSymm (double_scale _ _)
    (rationalLE_add_nonneg h h)) room

#print axioms double_scale
#print axioms half_norm

end LeanProofs.IPRA.Analysis.GaussianRationalRelativeNormAlgebra
