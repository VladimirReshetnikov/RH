import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyNorm

/-! # Moving an ideal member through a homothety

Write Y = Bw using its lattice witness. The reverse change of
generators gives L(X)B = bAV, so AVw lies in A and b(AVw) = XY. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (zeroMat subst_zeroMat)
open RationalCosetCode (witness subst_witness latticeMem sameLattice
  product_of_code_zero code_zero_of_product)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalMatrixAlgebra (matMul subst_matMul matEq matEq_refl matEq_trans matEq_symm
  matMul_assoc matMul_congr_right matMul_replace_left)
open RationalMatrixScaling (scaleMat scaleMat_mul_right)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B X Y b U V : PTm n}

def moveMember (A B d V Y : PTm n) :=
  matMul A (matMul V (witness B d Y (zeroMat d one)) d d one) d d one

ipra_subst moveMember [subst_matMul,subst_witness,subst_zeroMat]

theorem move_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (z : Γ ⊢[PRAAx] fullIdeal E B d)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (mem : Γ ⊢[PRAAx] latticeMem B d Y)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaleMat (natCode b) A d d) d U V) :
    let Z := moveMember A B d V Y
    Γ ⊢[PRAAx] integerRect Z d one ⋏ latticeMem A d Z ⋏
      matEq (algMul E d X Y) (scaleMat (natCode b) Z d one) d one := by
  intro Z
  let w := witness B d Y (zeroMat d one)
  have h := product_of_code_zero z.andE₁ z.andE₂.andE₁ iy mem
  have iv := integer_mul span.andE₂.andE₁ h.andE₁
  have iz := integer_mul a.andE₁ iv
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  refine .andI iz (.andI (code_zero_of_product a.andE₁ a.andE₂.andE₁ hd iz iv (matEq_refl _ _ _)) ?_)
  exact ipra_chain matEq_trans [
    matMul_congr_right (regRep E d X) d d one h.andE₂,
    matEq_symm (matMul_assoc (regRep E d X) B w d d d one),
    matEq_symm (matMul_replace_left w one span.andE₂.andE₂.andE₂),
    scaleMat_mul_right (natCode b) A (matMul V w d d one) d d one]

#print axioms subst_moveMember
#print axioms move_member

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
