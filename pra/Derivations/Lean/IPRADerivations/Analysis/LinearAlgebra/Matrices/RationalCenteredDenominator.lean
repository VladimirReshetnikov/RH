import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuaternionCenter
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralQuaternion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualRetraction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceStack
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalTiltingDescent
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceIntegralFrame
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceConstraintWeight

/-! # Clearing the four-copy centered coordinate frame

Every entry of the basis at q has denominator dividing q(q−1).
The estimate uses integrality of the original four-squares factor and
does not depend on the sizes of the rational expressions encoding it. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalCenteredFrame

open_ipra
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode natCode_multiply subst_natCode)
open RationalCongruenceStack (scale_vcat)
open RationalDivision (rationalEq_of_eq rationalEq_refl)
open RationalDualRetraction (integer_transpose)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect subst_integerRect integer_rect_of_matEq integer_mul
  integer_add integer_neg integer_vcat integer_identity integer_kron)
open RationalLocalExceptional (scaleMat_add)
open RationalLocalInversion (scaleMat subst_scaleMat scaleMat_scaleMat wellFormedRect_scaleMat
  scaleMat_congr_matEq scaleMat_mul_left)
open RationalLocalTiltingDescent (scaleMat_sub)
open RationalMatrixAlgebra
open RationalMetricGraph.TraceOrder (integer_ones)
open RationalQuaternion (integer_factor)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U X d m q s : PTm n}

theorem scale_product (q s A d m : PTm n) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode (q*s)) A d m)
      (scaleMat (natCode q) (scaleMat (natCode s) A d m) d m) d m :=
  matEq_symm (matEq_trans (scaleMat_scaleMat _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_of_eq (natCode_multiply q s)) (matEq_refl _ _ _)))

theorem row_integer (s d : PTm n) : Γ ⊢[PRAAx] integerRect (row s d) d (s*d) := by
  have h : Γ ⊢[PRAAx] integerRect (row s d) (one*d) (s*d) :=
    integer_kron (integer_ones s) (integer_identity d)
  ipra_rw [one_mul d] at h using [subst_integerRect]
  exact h

theorem correction_integer (hs : Γ ⊢[PRAAx] le one s)
    (iu : Γ ⊢[PRAAx] integerRect U d m)
    (ix : Γ ⊢[PRAAx] integerRect (scaleMat (natCode q) X d m) d m) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode (q*s)) (correction U X d m s) d m) d m := by
  refine integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) (matEq_trans (scale_product _ _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) (scale_divide _ _ _ hs))
      (scaleMat_add _ _ _ _ _))) ?_
  exact integer_add ix (integer_scale q iu)

theorem frame_integer (hs : Γ ⊢[PRAAx] le one s)
    (iu : Γ ⊢[PRAAx] integerRect U d m)
    (ix : Γ ⊢[PRAAx] integerRect (scaleMat (natCode q) X d m) d m) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode (q*s)) (frame U X d m s) (d+m) m) (d+m) m := by
  let C := correction U X d m s
  let a := natCode (q*s)
  have i₁ : Γ ⊢[PRAAx] integerRect (scaleMat a X d m) d m := by
    unfold a
    ipra_rw [mul_comm q s] using [subst_integerRect,subst_scaleMat,subst_natCode]
    exact integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) (scale_product _ _ _ _ _)
      (integer_scale s ix)
  have i₂ : Γ ⊢[PRAAx] integerRect (scaleMat a (matMul (transpose U d m) C m d m) m m) m m :=
    integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) (matEq_symm (scaleMat_mul_left _ _ _ _ _ _))
      (integer_mul (integer_transpose iu) (correction_integer hs iu ix))
  have i₃ : Γ ⊢[PRAAx] integerRect (scaleMat a (lower U C d m) m m) m m :=
    integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) (scaleMat_sub _ _ _ _ _)
      (integer_add (integer_scale _ (integer_identity m)) (integer_neg i₂))
  exact integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _) (scale_vcat _ _ _ _ _ _)
    (integer_vcat i₁ i₃)

theorem contrast_integer (hq : Γ ⊢[PRAAx] le two q) :
    let b := q * num 4
    let k := pred q * num 4
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode (q*pred q)) (contrast q) b k) b k := by
  intro b k
  let U := row (pred q) (num 4)
  have iu := row_integer (Γ := Γ) (pred q) (num 4)
  have ix : Γ ⊢[PRAAx] integerRect (scaleMat (natCode q) (top U q k) (num 4) k) (num 4) k :=
    integer_rect_of_matEq (wellFormedRect_scaleMat _ _ _ _)
      (scale_divide _ _ _ (le_trans Common.one_le_two hq)) (integer_mul (integer_factor _) iu)
  have h := frame_integer (pred_positive hq) iu ix
  ipra_rw [row_width (num 4) (Common.pos_of_two_le hq)] at h using [subst_integerRect,subst_scaleMat]
  exact h

#print axioms scale_product
#print axioms correction_integer
#print axioms frame_integer
#print axioms contrast_integer

end LeanProofs.IPRA.Analysis.RationalCenteredFrame
