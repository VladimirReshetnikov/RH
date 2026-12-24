import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinateDegree
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyComposition

/-! # The kernel degree divides the norm of any integral solution

Transport Tα = mY into ideal coordinates. The kernel retraction
then factors the action of α through the level basis over the
integers. Taking absolute determinants also covers zero norm. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (weight_factor)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matEq_symm matEq_trans matMul matMul_congr_left
  matMul_replace_left matMul_replace_right)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul regRep regRep_congr_matEq regRep_scale)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T m α Y : PTm n}

theorem action_solution (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (iα : Γ ⊢[PRAAx] integerRect α d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d T α) (scaleMat (natCode m) Y d one) d one) :
    Γ ⊢[PRAAx] matEq (matMul (idealAction E A d T) (idealAction E A d α) d d d)
      (scaleMat (natCode m) (idealAction E A d Y) d d) d d := by
  apply RationalKernelProduct.cancel_left a.andE₂.andE₁
  exact ipra_chain matEq_trans [
    matMul_replace_left (idealAction E A d α) d (action_data ord a it).andE₂,
    matMul_replace_right (regRep E d T) d (action_data ord a iα).andE₂,
    matEq_symm (multiplied_product A T α ord.andE₁.andE₁.andE₁),
    matMul_congr_left A d d d (regRep_congr_matEq (E := E) eq),
    matMul_congr_left A d d d (regRep_scale (natCode m) E d Y),
    scaleMat_mul_right (natCode m) (regRep E d Y) A d d d,
    scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm (action_data ord a iy).andE₂),
    matEq_symm (scaleMat_mul_left (natCode m) A (idealAction E A d Y) d d d)]

theorem kernel_divides_norm (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) (iα : Γ ⊢[PRAAx] integerRect α d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d T α) (scaleMat (natCode m) Y d one) d one) :
    Γ ⊢[PRAAx] dvd (kernelDegree E A d T m) (norm E d α) := by
  have h := (RationalLevelBasis.spec (action_data ord a it).andE₁ hm (le_refl d)).andE₁
  have l := (action_data ord a iα).andE₁
  have g := RationalKernelProduct.recover hm h l (action_data ord a iy).andE₁
    (action_solution ord a it iα iy eq)
  have f := weight_factor h.andE₂.andE₁ g.andE₁ l g.andE₂
  exact dvd_congr_left (kernel_weight ord a it hm).eqSymm
    (dvd_congr (action_weight ord a iα) (dvd_of_multiple f.eqSymm))

#print axioms action_solution
#print axioms kernel_divides_norm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
