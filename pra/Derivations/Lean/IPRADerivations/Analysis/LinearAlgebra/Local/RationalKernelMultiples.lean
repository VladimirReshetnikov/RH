import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAnnihilatorMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelInclusion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelClass

/-! # How a residue multiple changes the kernel

Testing the original generators gives the inclusion for the entire
ideal. Multiplying a residue can only decrease the kernel index. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn subst_latticeMem)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalLatticeBox (integer_column rectKey subst_rectKey)
open RationalStarAlgebraTraceForm (algMul subst_algMul subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A m T Z U : PTm n}

theorem kernel_columns_multiple (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hm : Γ ⊢[PRAAx] le one m)
    (it : Γ ⊢[PRAAx] integerRect T d one) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (iu : Γ ⊢[PRAAx] integerRect U d one)
    (key : Γ ⊢[PRAAx] rectKey T d one m ≐ rectKey (algMul E d Z U) d one m) :
    Γ ⊢[PRAAx] columnsIn (idealKernel E A d T m) (idealKernel E A d Z m) d d := by
  unfold columnsIn
  ipra_enter [hj] with [ord,a,hm,it,iz,iu,key] using [subst_orderData,subst_fullIdeal,
    subst_integerRect,subst_rectKey,subst_algMul,subst_idealKernel,subst_latticeMem,subst_colOfMat]
  have k := kernel_full ord a iz hm
  exact kernel_congr_multiple ord a iz hm (integer_column k.andE₁ hj)
    (ideal_column ord k hj) it iu key

theorem kernel_degree_multiple (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hm : Γ ⊢[PRAAx] le one m)
    (it : Γ ⊢[PRAAx] integerRect T d one) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (iu : Γ ⊢[PRAAx] integerRect U d one)
    (key : Γ ⊢[PRAAx] rectKey T d one m ≐ rectKey (algMul E d Z U) d one m) :
    Γ ⊢[PRAAx] le (kernelDegree E A d T m) (kernelDegree E A d Z m) :=
  kernel_degree_le ord a it iz hm (kernel_columns_multiple ord a hm it iz iu key)

#print axioms kernel_columns_multiple
#print axioms kernel_degree_multiple

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
