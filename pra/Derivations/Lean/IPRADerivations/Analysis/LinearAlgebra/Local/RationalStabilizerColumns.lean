import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderMaximalAt
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest

/-! # Recognizing multipliers that carry A into mA

Test the generators of the full ideal. The image condition
says precisely that all those generators lie in the kernel. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn columnsIn_at subst_columnsIn latticeMem latticeMem_congr subst_latticeMem)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_regular)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq_symm)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (algMul colOfMat subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T m X j : PTm n}

def stabilizes (E A d T m : PTm n) :=
  columnsIn (scaleMat (natCode m) A d d) (multiplied E A d T) d d

ipra_subst stabilizes [subst_columnsIn,subst_scaleMat,subst_natCode,subst_multiplied]

theorem stabilizer_column (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] Fm.iff
      (latticeMem (scaleMat (natCode m) A d d) d (colOfMat (multiplied E A d T) j d))
      (latticeMem (scaleMat (natCode m) A d d) d (algMul E d T (colOfMat A j d))) := by
  have b := dilation_full ord a hm
  have base := ord.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have ix := integer_product base it (integer_column a.andE₁ hj)
  have iy := integer_column (integer_mul (integer_regular base it) a.andE₁) hj
  have eq := multiplied_column E A T hj
  refine .iffI ?_ ?_
  · ipra_enter [h] with [b,hd,ix,iy,eq]
    exact latticeMem_congr b.andE₁ b.andE₂.andE₁ hd iy ix (matEq_symm eq) h
  · ipra_enter [h] with [b,hd,ix,iy,eq]
    exact latticeMem_congr b.andE₁ b.andE₂.andE₁ hd ix iy eq h

theorem stabilizer_columns (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] Fm.iff (stabilizes E A d T m) (columnsIn (idealKernel E A d T m) A d d) := by
  unfold stabilizes
  refine .iffI ?_ ?_
  all_goals
    ipra_enter [h] with [ord,a,it,hm]
    unfold columnsIn
    ipra_enter [hj] with [ord,a,it,hm,h] using [subst_orderData,subst_fullIdeal,subst_integerRect,
      subst_columnsIn,subst_idealKernel,subst_scaleMat,subst_natCode,subst_multiplied,
      subst_latticeMem,subst_colOfMat]
    have eq := (stabilizer_column ord a it hm hj).iffTrans
      (kernel_scale_iff ord a hm it (integer_column a.andE₁ hj) (ideal_column ord a hj)).iffSymm
  · exact eq.iffMp (columnsIn_at h hj)
  · exact eq.iffMpr (columnsIn_at h hj)

#print axioms stabilizer_column
#print axioms stabilizer_columns

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
