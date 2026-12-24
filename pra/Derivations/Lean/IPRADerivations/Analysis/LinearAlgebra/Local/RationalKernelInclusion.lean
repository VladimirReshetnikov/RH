import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeIndexEquality
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelDegree

/-! # Kernel inclusion and relative indices

A larger kernel has smaller or equal index in the ambient ideal.
The reverse inequality then gives the reverse inclusion. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn latticeMem sameLattice_of_index sameLattice_symm sameLattice_mem)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A T Z m X : PTm n}

theorem kernel_degree_le (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (hm : Γ ⊢[PRAAx] le one m)
    (inc : Γ ⊢[PRAAx] columnsIn (idealKernel E A d T m) (idealKernel E A d Z m) d d) :
    Γ ⊢[PRAAx] le (kernelDegree E A d T m) (kernelDegree E A d Z m) := by
  have f := subideal_index (kernel_full ord a iz hm) (kernel_full ord a it hm) inc
  have h : Γ ⊢[PRAAx] le (weight (idealKernel E A d T m) d) (weight (idealKernel E A d Z m) d) :=
    le_congr (Common.mul_one_right _) f.andE₂ (mul_le_mul_left _ f.andE₁)
  exact Common.mul_cancel_le a.andE₂.andE₁
    (le_congr (kernel_volume ord a it hm).eqSymm (kernel_volume ord a iz hm).eqSymm h)

theorem kernel_reverse_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (it : Γ ⊢[PRAAx] integerRect T d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (hm : Γ ⊢[PRAAx] le one m)
    (inc : Γ ⊢[PRAAx] columnsIn (idealKernel E A d T m) (idealKernel E A d Z m) d d)
    (rev : Γ ⊢[PRAAx] le (kernelDegree E A d Z m) (kernelDegree E A d T m))
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d X) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E A d Z m) d X := by
  have t := kernel_full ord a it hm
  have z := kernel_full ord a iz hm
  have eq := le_antisymm (kernel_degree_le ord a it iz hm inc) rev
  have same : Γ ⊢[PRAAx] weight (idealKernel E A d T m) d ≐ weight (idealKernel E A d Z m) d :=
    ipra_chain [← kernel_volume ord a it hm,congrMul (.eqRefl _) eq,kernel_volume ord a iz hm]
  have span := sameLattice_of_index t.andE₁ t.andE₂.andE₁ z.andE₁ inc same
  exact sameLattice_mem z.andE₁ z.andE₂.andE₁ t.andE₁ t.andE₂.andE₁
    ord.andE₂.andE₂.andE₂.andE₂ ix (sameLattice_symm span) mx

#print axioms kernel_degree_le
#print axioms kernel_reverse_member

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
