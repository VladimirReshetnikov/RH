import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalUpperAddition
import IPRADerivations.Analysis.RationalArithmetic.RationalDivision

/-! # Cancelling a shared summand in one-sided rational bounds -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRealUpperCancellation

open_ipra
open GaussianRationalHorner (qadd)
open RationalArithmetic (add negative recode)
open RationalGaussianEmbedding (scalarZero)
open RationalValueBounds (upper upper_congr upper_order_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Subtract the shared addend and undo the recoding of the remaining term. -/
theorem cancel_add (a b A B : PTm n) (h : Γ ⊢[PRAAx] upper (add a b) a A B) :
    Γ ⊢[PRAAx] upper b scalarZero A B := by
  have shifted := RationalUpperAddition.add_upper_order_right (c := negative a) (d := negative a) h (le_refl _)
  have reduced : Γ ⊢[PRAAx] add (add a b) (negative a) ≐ recode b :=
    (RationalAlgebra.add_associative a b (negative a)).eqTrans (RationalDivision.add_subtract_cancel_left a b)
  exact upper_order_left b (recode b) scalarZero A B
    (RationalArgmin.eq_le (RationalArithmetic.recode_equal b).eqSymm)
    (upper_congr reduced (RationalDivision.subtract_self a) (.eqRefl _) (.eqRefl _) shifted)

theorem cancel_real_add (u v A B : PTm n)
    (h : Γ ⊢[PRAAx] upper (fstT (qadd u v)) (fstT u) A B) :
    Γ ⊢[PRAAx] upper (fstT v) scalarZero A B :=
  cancel_add (fstT u) (fstT v) A B
    (upper_congr (RationalGaussianRealPart.real_add u v) (.eqRefl _) (.eqRefl _) (.eqRefl _) h)

end LeanProofs.IPRA.Analysis.GaussianRealUpperCancellation
