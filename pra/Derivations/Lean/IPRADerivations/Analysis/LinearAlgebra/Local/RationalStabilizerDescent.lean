import IPRADerivations.Analysis.LinearAlgebra.Local.RationalStabilizerInside

/-! # Descent in the denominator of a stabilizer

Testing Ce writes T as mY. Cancel m in the test at each generator
to see that Y stabilizes the ideal at denominator C. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem columnsIn subst_latticeMem)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLatticeBox (integer_column)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq matEq_trans matEq_symm subst_matEq)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T m X Y j C : PTm n}
open RationalAlgebraQuotient (view)
open RationalMatrixValuation (nat_scale_mul nat_scale_congr)

private theorem descend (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hc : Γ ⊢[PRAAx] le one C)
    (hm : Γ ⊢[PRAAx] le one m) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (h : Γ ⊢[PRAAx] stabilizes E A d T (C*m))
    (eq : Γ ⊢[PRAAx] matEq T (scaleMat (natCode m) Y d one) d one) :
    Γ ⊢[PRAAx] stabilizes E A d Y C := by
  refine (stabilizer_columns ord a iy hc).iffMpr ?_
  unfold columnsIn
  ipra_enter [hj] with [ord,a,it,hc,hm,iy,h,eq] using [subst_orderData,subst_fullIdeal,
    subst_integerRect,subst_stabilizes,subst_matEq,subst_scaleMat,subst_natCode,
    subst_idealKernel,subst_latticeMem,subst_colOfMat]
  have ix := integer_column a.andE₁ hj
  have mx := ideal_column ord a hj
  ipra_rcases stabilizer_image ord a it (Common.one_le_mul _ _ hc hm) h ix mx as ⟨iz,mz,f⟩
  refine kernel_member ord a iy hc ix mx iz mz (cancel_scale hm ?_)
  refine matEq_trans ?_ (matEq_symm (nat_scale_mul _ _ _ _ _))
  refine matEq_trans ?_ (matEq_trans f (nat_scale_congr _ _ _ (mul_comm _ _)))
  have c := ord.andE₁.andE₁
  ipra_alg_expr c with [eq]
  linear_combination -view c (RationalStarAlgebraTraceForm.colOfMat _ _ _) * eq

theorem stabilizer_descent (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hc : Γ ⊢[PRAAx] le one C)
    (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] stabilizes E A d T (C*m))
    (unit : Γ ⊢[PRAAx] latticeMem A d (scaleMat (natCode C) e d one)) :
    let Y := kernelValue E A d T (C*m) (scaleMat (natCode C) e d one)
    Γ ⊢[PRAAx] integerRect Y d one ⋏ stabilizes E A d Y C ⋏
      matEq T (scaleMat (natCode m) Y d one) d one := by
  ipra_rcases stabilizer_multiple ord a it (Common.one_le_mul _ _ hc hm) h unit as ⟨iy,_,eq⟩
  have f := cancel_scale hc (matEq_trans eq (matEq_symm (nat_scale_mul C m _ _ _)))
  exact ipra_and [iy,descend ord a it hc hm iy h f,f]

#print axioms stabilizer_descent

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
