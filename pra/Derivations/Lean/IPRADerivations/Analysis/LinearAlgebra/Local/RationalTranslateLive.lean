import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTranslateSeparation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyIdentity

/-! # Nonvanishing and small products of translates

The unit is an admissible multiplier in positive dimension.
A product inside the diameter of the box has zero multiplier. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 830000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalColumnHeight (height height_zero height_congr zero_of_height_zero)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D m X Y U : PTm n}

theorem translate_live (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hx : Γ ⊢[PRAAx] le (height X d) m) :
    Γ ⊢[PRAAx] neg (vecZero (unitTranslate e d D m X) d) := by
  have c := ord.andE₁.andE₁
  have ie := ord.andE₂.andE₂.andE₁
  have nz := unit_live c.andE₁ ord.andE₂.andE₂.andE₂.andE₂
  have gap := translate_separation ord hm ix hx ie nz
  have it := translate_integer D m ie ix
  have eq := height_congr (integer_product ord.andE₂.andE₁ it ie) it (by ipra_alg_expr c)
  have pos := lt_of_le_of_lt (zero_le _) (lt_congr (.eqRefl _) eq gap)
  exact .impI (lt_irrefl zero _ (lt_congr (.eqRefl zero) (height_zero Prf.hyp0) pos.wk))

theorem translate_small_product (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hx : Γ ⊢[PRAAx] le (height X d) m)
    (iu : Γ ⊢[PRAAx] integerRect U d one)
    (small : Γ ⊢[PRAAx] le (height (algMul E d (unitTranslate e d D m X) U) d) (two * m)) :
    Γ ⊢[PRAAx] vecZero U d := by
  ipra_cases eq_or_ne (height U d) zero as [off,on] with [ord,hm,ix,hx,iu,small]
  · exact zero_of_height_zero off
  · have nz : _ ⊢[PRAAx] neg (vecZero U d) := .impI (on.wk.impE (height_zero Prf.hyp0))
    exact lt_irrefl _ _ (lt_of_lt_of_le (translate_separation ord hm ix hx iu nz) small)

#print axioms translate_live
#print axioms translate_small_product

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
