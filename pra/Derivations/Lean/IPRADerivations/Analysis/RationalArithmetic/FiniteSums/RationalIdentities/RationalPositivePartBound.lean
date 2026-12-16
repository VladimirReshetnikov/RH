import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # A weighted upper bound for the positive part

The rational maximum recodes one of its arguments. Multiplication
respects this recoding, so a bound shared by both products also
bounds the product with the maximum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalClearedSums

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_order)
open RationalArgmin (rationalLE rationalLE_congr left)
open RationalArithmetic (multiply maximum_left maximum_right recode_equal)
open RationalAlgebra (multiply_congr)
open RationalDivision (multiply_rationalEq_congr rationalEq_refl multiply_zero_left multiply_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem multiply_maximum_le {r a b c : PTm n}
    (ha : Γ ⊢[PRAAx] rationalLE (multiply r a) c)
    (hb : Γ ⊢[PRAAx] rationalLE (multiply r b) c) :
    Γ ⊢[PRAAx] rationalLE (multiply r (RationalArithmetic.maximum a b)) c := by
  refine .orE (lt_or_le (left b a) (left a b)) ?_ ?_
  · refine rationalLE_congr (Prf.eqSymm ?_) (.eqRefl _) ha.wk
    exact (multiply_congr (.eqRefl r) (maximum_left a b Prf.hyp0)).eqTrans
      (multiply_rationalEq_congr (rationalEq_refl r) (recode_equal a))
  · refine rationalLE_congr (Prf.eqSymm ?_) (.eqRefl _) hb.wk
    exact (multiply_congr (.eqRefl r) (maximum_right a b Prf.hyp0)).eqTrans
      (multiply_rationalEq_congr (rationalEq_refl r) (recode_equal b))

theorem zero_weight_le (a C : PTm n) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode zero) a) (natCode C) :=
  rationalLE_congr (multiply_zero_left a).eqSymm (.eqRefl _) (natCode_order _ _ (zero_le C))

theorem positive_part_le {r a C : PTm n}
    (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode r) a) (natCode C)) :
    Γ ⊢[PRAAx] rationalLE (multiply (natCode r) (RationalArithmetic.maximum (natCode zero) a))
      (natCode C) :=
  multiply_maximum_le (rationalLE_congr (multiply_zero_right (natCode r)).eqSymm
    (.eqRefl _) (natCode_order _ _ (zero_le C))) h

#print axioms zero_weight_le
#print axioms positive_part_le

end LeanProofs.IPRA.Analysis.RationalClearedSums
