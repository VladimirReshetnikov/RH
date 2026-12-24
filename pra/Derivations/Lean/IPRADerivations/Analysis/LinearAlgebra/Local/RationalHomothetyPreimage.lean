import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyMember
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClassTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjugateColumn

/-! # Recovering a member through a homothety

Write Z = Aw using the canonical witness. The forward inclusion
L(X)BU = bA supplies Y = BUw with XY = bZ. For the chosen class
comparison, U is the integral adjugate of the reverse change. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalCosetCode (witness latticeMem sameLattice product_of_code_zero code_zero_of_product)
open RationalDivision (rationalEq_refl)
open RationalGaugeMinimum (image_zero)
open RationalIntegralAdjugate (weight adj subst_adj)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matMul matEq matEq_refl matEq_trans matEq_symm matMul_assoc matMul_replace_left)
open RationalMatrixScaling (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalOrthogonalBasis (vecZero)
open RationalPositiveDefiniteEquivalence (vecZero_congr_matEq vecZero_zeroMat matEq_zeroMat_of_vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B X Y Z b U V : PTm n}

theorem preimage_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (z : Γ ⊢[PRAAx] fullIdeal E B d)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (mem : Γ ⊢[PRAAx] latticeMem A d Z)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaleMat (natCode b) A d d) d U V) :
    let Y := moveMember B A d U Z
    Γ ⊢[PRAAx] integerRect Y d one ⋏ latticeMem B d Y ⋏
      matEq (algMul E d X Y) (scaleMat (natCode b) Z d one) d one := by
  intro Y
  let w := witness A d Z (zeroMat d one)
  have h := product_of_code_zero a.andE₁ a.andE₂.andE₁ iz mem
  have iu := integer_mul span.andE₁ h.andE₁
  have iy := integer_mul z.andE₁ iu
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  refine ipra_and [iy,code_zero_of_product z.andE₁ z.andE₂.andE₁ hd iy iu (matEq_refl _ _ _),?_]
  exact ipra_chain matEq_trans [
    matEq_symm (matMul_assoc (regRep E d X) B (matMul U w d d one) d d d one),
    matMul_replace_left w one span.andE₂.andE₂.andE₁,
    scaleMat_mul_right (natCode b) A w d d one,
    scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm h.andE₂)]

theorem preimage_live (hb : Γ ⊢[PRAAx] le one b) (lz : Γ ⊢[PRAAx] neg (vecZero Z d))
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode b) Z d one) d one) :
    Γ ⊢[PRAAx] neg (vecZero Y d) := by
  have zero : Γ ⊢[PRAAx] matEq (scaleMat (natCode b) (zeroMat d one) d one) (zeroMat d one) d one :=
    by ipra_mat_expr
  refine .impI (lz.wk.impE (vecZero_congr_matEq ?_ (vecZero_zeroMat d)))
  apply cancel_scale hb.wk
  exact ipra_chain matEq_trans [zero.wk,
    matEq_symm (matEq_zeroMat_of_vecZero (image_zero (regRep E d X) d Prf.hyp0)),eq.wk]

def receiveMember (E e d D A B Z : PTm n) :=
  moveMember B A d (adj (memberChange E e d D A B) d) Z

ipra_subst receiveMember [subst_moveMember,subst_adj,subst_memberChange]

theorem receive_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (z : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (mem : Γ ⊢[PRAAx] latticeMem A d Z)
    (lz : Γ ⊢[PRAAx] neg (vecZero Z d)) :
    let X := multiplier E e d D A B
    let Y := receiveMember E e d D A B Z
    Γ ⊢[PRAAx] integerRect Y d one ⋏ latticeMem B d Y ⋏ neg (vecZero Y d) ⋏
      (relativeSize E B d Y ≐ relativeSize E A d Z) ⋏
      matEq (algMul E d X Y) (scaleMat (natCode (weight B d)) Z d one) d one := by
  ipra_rcases homothetyBit_spec ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    a.andE₁ a.andE₂.andE₁ z.andE₁ z.andE₂.andE₁ hit as ⟨ix,_,_,span⟩
  ipra_rcases preimage_member (b := weight B d) ord a z iz mem span as ⟨iy,my,eq⟩
  exact ipra_and [iy,my,preimage_live z.andE₂.andE₁ lz eq,
    homothety_size ord a z ix iy iz my mem span eq,eq]

#print axioms preimage_member
#print axioms preimage_live
#print axioms subst_receiveMember
#print axioms receive_member

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
