import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealData

/-! # Action of a rectangular intertwiner on the unit

If W sends u to m times the unit, applying the intertwining equation
to u recovers Y. A quotient R of L(z) W by m then gives a quotient
of Yz by m whose regular action on W has quotient R B. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCoupled (algMul_comm)
open RationalDivision (rationalEq_refl)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algCoords_regRep algMul regRep regRep_algMul
  regRep_congr_matEq regRep_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D m W u h Y B z R : PTm n}

theorem intertwiner_value (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m)
    (unit : Γ ⊢[PRAAx] matEq (matMul W u d h one) (scaleMat (natCode m) e d one) d one)
    (link : Γ ⊢[PRAAx] matEq (matMul (regRep E d Y) W d d h)
      (scaleMat (natCode m) (matMul W B d h h) d h) d h) :
    Γ ⊢[PRAAx] matEq Y (matMul W (matMul B u h h one) d h one) d one := by
  have act := algCoords_regRep E e d Y ord.andE₁.andE₁.andE₁
  apply cancel_scale hm
  exact ipra_chain matEq_trans [
    scaleMat_congr_matEq (rationalEq_refl (natCode m)) (matEq_symm act),
    matEq_symm (scaleMat_mul_left (natCode m) (regRep E d Y) e d d one),
    matMul_congr_right (regRep E d Y) d d one (matEq_symm unit),
    matEq_symm (matMul_assoc (regRep E d Y) W u d d h one),
    matMul_congr_left u d h one link,
    scaleMat_mul_right (natCode m) (matMul W B d h h) u d h one,
    scaleMat_congr_matEq (rationalEq_refl (natCode m)) (matMul_assoc W B u d h h one)]

theorem intertwiner_action (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hm : Γ ⊢[PRAAx] le one m)
    (unit : Γ ⊢[PRAAx] matEq (matMul W u d h one) (scaleMat (natCode m) e d one) d one)
    (link : Γ ⊢[PRAAx] matEq (matMul (regRep E d Y) W d d h)
      (scaleMat (natCode m) (matMul W B d h h) d h) d h)
    (test : Γ ⊢[PRAAx] matEq (matMul (regRep E d z) W d d h)
      (scaleMat (natCode m) R d h) d h) :
    let v := matMul R (matMul B u h h one) d h one
    Γ ⊢[PRAAx] matEq (algMul E d Y z) (scaleMat (natCode m) v d one) d one ⋏
      matEq (matMul (regRep E d v) W d d h)
        (scaleMat (natCode m) (matMul R B d h h) d h) d h := by
  intro v
  let w := matMul B u h h one
  let Z := regRep E d z
  have val := intertwiner_value ord hm unit link
  have mul : Γ ⊢[PRAAx] matEq (algMul E d z Y) (scaleMat (natCode m) v d one) d one :=
    ipra_chain matEq_trans [matMul_congr_right Z d d one val,
      matEq_symm (matMul_assoc Z W w d d h one), matMul_congr_left w d h one test,
      scaleMat_mul_right (natCode m) R w d h one]
  refine .andI (matEq_trans (algMul_comm ord.andE₁.andE₁ Y z) mul) (cancel_scale hm ?_)
  have reg := ipra_chain matEq_trans [matEq_symm (regRep_scale (natCode m) E d v),
    regRep_congr_matEq (E := E) (matEq_symm mul),
    regRep_algMul E e d z Y ord.andE₁.andE₁.andE₁]
  have right := ipra_chain matEq_trans [matEq_symm (matMul_assoc Z W B d d h h),
    matMul_congr_left B d h h test, scaleMat_mul_right (natCode m) R B d h h]
  exact ipra_chain matEq_trans [
    matEq_symm (scaleMat_mul_right (natCode m) (regRep E d v) W d d h),
    matMul_congr_left W d d h reg, matMul_assoc Z (regRep E d Y) W d d d h,
    matMul_congr_right Z d d h link, scaleMat_mul_left (natCode m) Z (matMul W B d h h) d d h,
    scaleMat_congr_matEq (rationalEq_refl (natCode m)) right]

#print axioms intertwiner_value
#print axioms intertwiner_action

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
