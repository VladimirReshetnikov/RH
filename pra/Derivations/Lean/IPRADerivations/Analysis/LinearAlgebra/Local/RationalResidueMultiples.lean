import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeRectProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeResidue
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData

/-! # Multiples in the residue algebra

An integral column belongs to the scalar lattice precisely when it
has the residue key of zero. This test passes to every multiple, and
a congruence T = ZU extends to Ta = Z(Ua) at the same modulus. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalBorderScale (border)
open RationalCoprimeResidue (weight_border)
open RationalCosetCode (latticeMem product_of_code_zero code_zero_of_product)
open RationalCoupled (algMul_comm)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_regular integer_zero integer_border)
open RationalLatticeBox (rectKey rectKey_same rectKey_quotient rectKey_congr rectKey_mul_left)
open RationalMatrixAlgebra (matMul matEq identityMat matMul_id_left matEq_trans matEq_symm)
open RationalMatrixScaling (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub_zero_right)
open RationalSelectedTests (algMul_assoc)
open RationalStarAlgebraTraceForm (algMul regRep)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D p Z U T a : PTm n}

private theorem border_action (p d X : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (border p d) X d d one) (scaleMat (natCode p) X d one) d one :=
  matEq_trans (scaleMat_mul_right (natCode p) (identityMat d) X d d one)
    (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_left X d one))

theorem border_iff_key_zero (hd : Γ ⊢[PRAAx] le one d) (hp : Γ ⊢[PRAAx] le one p)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (border p d) d Z)
      (rectKey Z d one p ≐ rectKey (zeroMat d one) d one p) := by
  have ib := integer_border (Γ := Γ) p d
  have pos := le_congr (.eqRefl one) (weight_border p d).eqSymm (pw_one_le hp d)
  have io := integer_zero (Γ := Γ) d one
  refine .iffI ?_ ?_
  · ipra_enter [h] with [ib,pos,iz,hp,io]
    have f := product_of_code_zero ib pos iz h
    exact rectKey_same hp iz io f.andE₁ (matEq_trans (matSub_zero_right _ _ _)
      (matEq_trans f.andE₂ (border_action p d _)))
  · ipra_enter [h] with [ib,pos,hd,iz,hp,io]
    have f := rectKey_quotient hp iz io h
    exact code_zero_of_product ib pos hd iz f.andE₁
      (matEq_trans (matEq_symm (matSub_zero_right _ _ _))
        (matEq_trans f.andE₂ (matEq_symm (border_action p d _))))

theorem residue_equal (hd : Γ ⊢[PRAAx] le one d) (hp : Γ ⊢[PRAAx] le one p)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (it : Γ ⊢[PRAAx] integerRect T d one)
    (key : Γ ⊢[PRAAx] rectKey T d one p ≐ rectKey Z d one p)
    (hz : Γ ⊢[PRAAx] latticeMem (border p d) d Z) :
    Γ ⊢[PRAAx] latticeMem (border p d) d T :=
  (border_iff_key_zero hd hp it).iffMpr (key.eqTrans ((border_iff_key_zero hd hp iz).iffMp hz))

theorem residue_multiple (ord : Γ ⊢[PRAAx] orderData E e d D) (hp : Γ ⊢[PRAAx] le one p)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (iu : Γ ⊢[PRAAx] integerRect U d one)
    (it : Γ ⊢[PRAAx] integerRect T d one)
    (key : Γ ⊢[PRAAx] rectKey T d one p ≐ rectKey (algMul E d Z U) d one p)
    (hz : Γ ⊢[PRAAx] latticeMem (border p d) d Z) :
    Γ ⊢[PRAAx] latticeMem (border p d) d T := by
  have base := ord.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have io := integer_zero (Γ := Γ) d one
  have zero := (border_iff_key_zero hd hp iz).iffMp hz
  apply (border_iff_key_zero hd hp it).iffMpr
  exact ipra_chain [key,rectKey_congr hp (integer_product base iz iu) (integer_product base iu iz)
      (algMul_comm ord.andE₁.andE₁ Z U),
    rectKey_mul_left hp (integer_regular base iu) iz io zero,
    rectKey_congr hp (integer_product base iu io) io (matMul_zero_right d d one (regRep E d U))]

theorem residue_extend (ord : Γ ⊢[PRAAx] orderData E e d D) (hp : Γ ⊢[PRAAx] le one p)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (iu : Γ ⊢[PRAAx] integerRect U d one)
    (it : Γ ⊢[PRAAx] integerRect T d one) (ia : Γ ⊢[PRAAx] integerRect a d one)
    (key : Γ ⊢[PRAAx] rectKey T d one p ≐ rectKey (algMul E d Z U) d one p) :
    Γ ⊢[PRAAx] rectKey (algMul E d T a) d one p ≐ rectKey (algMul E d Z (algMul E d U a)) d one p := by
  have comm := ord.andE₁.andE₁
  have base := ord.andE₂.andE₁
  have izu := integer_product base iz iu
  exact ipra_chain [
    rectKey_congr hp (integer_product base it ia) (integer_product base ia it) (algMul_comm comm T a),
    rectKey_mul_left hp (integer_regular base ia) it izu key,
    rectKey_congr hp (integer_product base ia izu) (integer_product base iz (integer_product base iu ia))
      (matEq_trans (algMul_comm comm a (algMul E d Z U)) (algMul_assoc comm.andE₁ Z U a))]

#print axioms border_iff_key_zero
#print axioms residue_equal
#print axioms residue_multiple
#print axioms residue_extend

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
