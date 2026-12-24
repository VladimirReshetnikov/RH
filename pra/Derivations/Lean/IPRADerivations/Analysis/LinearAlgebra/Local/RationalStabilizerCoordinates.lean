import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelClass
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderIdeal

/-! # Stabilizer tests in ideal coordinates

A product belongs to the dilation of the ideal exactly when its
coordinates in the ideal basis belong to the same dilation of the order.
The two membership tests use the same integral witness. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBorderScale (border)
open RationalCosetCode (latticeMem product_of_code_zero code_zero_of_product)
open RationalCoupled (algMul_comm)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalKernelProduct (cancel_left)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A C X Y j : PTm n}

theorem dilation_coordinates (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (eq : Γ ⊢[PRAAx] matEq X (matMul A Y d d one) d one) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (scaleMat (natCode C) A d d) d X)
      (latticeMem (border C d) d Y) := by
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have b := dilation_full ord a hc
  have o := dilation_full ord (order_ideal ord) hc
  have factor : Γ ⊢[PRAAx] matEq (matMul A (border C d) d d d)
      (scaleMat (natCode C) A d d) d d :=
    matEq_trans (scaleMat_mul_left (natCode C) A (identityMat d) d d d)
      (scaleMat_congr_matEq (rationalEq_refl _) (matMul_id_right A d d))
  refine .iffI ?_ ?_
  · ipra_enter [h] with [a,b,o,hd,ix,iy,eq,factor]
    have f := product_of_code_zero b.andE₁ b.andE₂.andE₁ ix h
    refine code_zero_of_product o.andE₁ o.andE₂.andE₁ hd iy f.andE₁ ?_
    exact cancel_left a.andE₂.andE₁ (ipra_chain matEq_trans [matEq_symm eq,
      f.andE₂, matEq_symm (matMul_replace_left _ one factor)])
  · ipra_enter [h] with [b,o,hd,ix,iy,eq,factor]
    have f := product_of_code_zero o.andE₁ o.andE₂.andE₁ iy h
    refine code_zero_of_product b.andE₁ b.andE₂.andE₁ hd ix f.andE₁ ?_
    exact ipra_chain matEq_trans [eq, matMul_congr_right A d d one f.andE₂,
      matMul_replace_left _ one factor]

theorem stabilizer_coordinates (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hc : Γ ⊢[PRAAx] le one C)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] Fm.iff
      (latticeMem (scaleMat (natCode C) A d d) d (algMul E d X (colOfMat A j d)))
      (latticeMem (border C d) d
        (matMul (idealCoordinates E A d (colOfMat A j d)) X d d one)) := by
  have ij := integer_column a.andE₁ hj
  have f := fullIdeal_factor ord a ij (ideal_column ord a hj)
  exact dilation_coordinates ord a hc (integer_product ord.andE₂.andE₁ ix ij)
    (integer_mul f.andE₁ ix) (matEq_trans (algMul_comm ord.andE₁.andE₁ X (colOfMat A j d))
      (matEq_symm (matMul_replace_left X one f.andE₂)))

#print axioms dilation_coordinates
#print axioms stabilizer_coordinates

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
