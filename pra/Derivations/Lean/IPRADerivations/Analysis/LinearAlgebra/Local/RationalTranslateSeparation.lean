import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitTranslate
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalAlgebraExpressions
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightLaws

/-! # No small nonzero multiples of a translated column

The scalar part of the translate dominates the product of the
original column and the multiplier. The margin of three leaves
more than the entire diameter of the original box. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_add integer_neg)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)
open RationalColumnHeight (height height_scale height_congr height_pos height_sub)
open RationalMatrixTraceAndProjectors (matSub)
open RationalOrthogonalBasis (vecZero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D m X Y U : PTm n}

private theorem margin {F H T : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (hh : Γ ⊢[PRAAx] le one H)
    (bound : Γ ⊢[PRAAx] le ((F + num 3) * m * H) (T + F * H * m)) :
    Γ ⊢[PRAAx] lt (two * m) T := by
  have pos := le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left m hh)
  ipra_le! with [bound,pos,hm] using [lt]

theorem translate_separation (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hx : Γ ⊢[PRAAx] le (height X d) m)
    (iu : Γ ⊢[PRAAx] integerRect U d one) (live : Γ ⊢[PRAAx] neg (vecZero U d)) :
    Γ ⊢[PRAAx] lt (two * m) (height (algMul E d (unitTranslate e d D m X) U) d) := by
  unfold orderData at ord
  ipra_rcases ord as ⟨field,base,ie,cap,_⟩
  have c := field.andE₁
  have it := integer_product base (translate_integer D m ie ix) iu
  have ip := integer_product base ix iu
  let q := (factor d D + num 3) * m
  have eq : Γ ⊢[PRAAx] matEq (matSub (algMul E d (unitTranslate e d D m X) U)
      (algMul E d X U) d one) (scaleMat (natCode q) U d one) d one := by
    unfold unitTranslate q
    ipra_alg_expr c
  have h := height_congr (integer_add it (integer_neg ip)) (integer_scale q iu) eq
  have lo := le_congr (h.eqTrans (height_scale q iu)) (.eqRefl _) (height_sub it ip)
  have hi := le_trans (height_product c base cap ix iu) (mul_le_mul_left _ hx)
  exact margin hm (height_pos live) (le_trans lo (add_le_add_left _ hi))

#print axioms translate_separation

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
