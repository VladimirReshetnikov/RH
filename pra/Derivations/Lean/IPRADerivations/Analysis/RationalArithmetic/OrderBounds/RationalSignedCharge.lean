import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalTwoPointBound

/-! # Two-point lower bounds with signed endpoint values

At the two endpoints the signed factors need only agree after
multiplication. Outside the support both weighted terms vanish. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalTwoPointBound

open_ipra
open RationalAlgebra (add_congr multiply_congr)
open RationalArgmin (rationalLE eq_le)
open RationalArithmetic (add multiply negative)
open RationalDivision (multiply_zero_right rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero)
open RationalNormalForm (normalize_well_formed)
open RationalSignedInteger (natCode)
open RationalSumZero (add_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j u x y A M L Z : PTm n}

theorem pointwise_unit (hij : Γ ⊢[PRAAx] neg (i ≐ j))
    (hxy : Γ ⊢[PRAAx] rationalLE (multiply y y) (multiply x x))
    (hb : Γ ⊢[PRAAx] rationalLE (negative M) L ⋏ rationalLE L M)
    (left : Γ ⊢[PRAAx] (u ≐ i) ⟶ (M ≐ A) ⋏ (multiply y L ≐ multiply x A))
    (right : Γ ⊢[PRAAx] (u ≐ j) ⟶ (M ≐ A) ⋏ (multiply y L ≐ multiply x A)) :
    Γ ⊢[PRAAx] rationalLE (charge i j u (multiply (natCode two) (multiply (multiply x x) A)))
      (add (multiply (multiply x x) M) (multiply x (multiply y L))) :=
  pointwise hij (.impI (.orE .hyp0 (left.wk2.impE .hyp0) (right.wk2.impE .hyp0)))
    (.impI (.impI (.andI hxy.wk2 hb.wk2)))

theorem pointwise_zero (x A : PTm n) (hi : Γ ⊢[PRAAx] neg (u ≐ i))
    (hj : Γ ⊢[PRAAx] neg (u ≐ j)) (ht : Γ ⊢[PRAAx] M ≐ scalarZero)
    (hz : Γ ⊢[PRAAx] Z ≐ scalarZero) :
    Γ ⊢[PRAAx] rationalLE (charge i j u (multiply (natCode two) (multiply (multiply x x) A)))
      (add (multiply (multiply x x) M) (multiply x Z)) := by
  refine eq_le (rationalEq_of_eq ?_)
  exact ipra_chain [charge_of_miss _ hi hj,
    ← add_zero_right scalarZero (normalize_well_formed _ _ (le_refl one)),
    ← add_congr (multiply_zero_right (multiply x x)) (multiply_zero_right x),
    add_congr (multiply_congr (.eqRefl _) ht.eqSymm) (multiply_congr (.eqRefl _) hz.eqSymm)]

#print axioms pointwise_unit
#print axioms pointwise_zero

end LeanProofs.IPRA.Analysis.RationalTwoPointBound
