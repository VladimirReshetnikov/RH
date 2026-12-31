import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResidueMinimum

/-! # A minimum index among nonzero multiples gives a prime kernel

Write R for the minimizing residue. If X is outside its kernel,
RX is still nonzero, so the kernel of RX cannot have smaller index.
The inclusion in the other direction is automatic. Thus RXY = 0
modulo p implies RY = 0 whenever RX is nonzero. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (readRect_integer)
open RationalMatrixAlgebra (identityMat)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D Z p X Y : PTm n}

theorem minimum_degree_mul (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hp : Γ ⊢[PRAAx] le one p) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (nz : Γ ⊢[PRAAx] neg (latticeMem (border p d) d Z))
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (out : Γ ⊢[PRAAx] neg (latticeMem
      (idealKernel E (identityMat d) d (residueMinimum E e d p Z) p) d X)) :
    let R := residueMinimum E e d p Z
    Γ ⊢[PRAAx] le (kernelDegree E (identityMat d) d R p)
      (kernelDegree E (identityMat d) d (algMul E d R X) p) := by
  intro R
  have ih := readRect_integer (Γ := Γ) p d one (residueIndex E e d p Z)
  have ir := (residue_minimum ord hp iz nz).andE₁
  have key := residue_extend ord hp iz ih ir ix (.eqRefl _)
  have base := ord.andE₂.andE₁
  refine residue_minimal ord hp iz nz (integer_product base ih ix) (integer_product base ir ix) key ?_
  exact .impI (out.wk.impE ((order_kernel_iff ord hp ir ix).wk.iffMpr Prf.hyp0))

theorem minimum_kernel_prime (ord : Γ ⊢[PRAAx] orderData E e d D)
    (hp : Γ ⊢[PRAAx] le one p) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (nz : Γ ⊢[PRAAx] neg (latticeMem (border p d) d Z))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (out : Γ ⊢[PRAAx] neg (latticeMem
      (idealKernel E (identityMat d) d (residueMinimum E e d p Z) p) d X))
    (hit : Γ ⊢[PRAAx] latticeMem
      (idealKernel E (identityMat d) d (residueMinimum E e d p Z) p) d (algMul E d X Y)) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E (identityMat d) d (residueMinimum E e d p Z) p) d Y := by
  have ir := (residue_minimum ord hp iz nz).andE₁
  have ia := integer_product ord.andE₂.andE₁ ir ix
  have a := order_ideal ord
  have inc := kernel_columns_multiple ord a hp ia ir ix (.eqRefl _)
  exact kernel_reverse_member ord a ia ir hp inc (minimum_degree_mul ord hp iz nz ix out) iy
    ((kernel_reassociate ord hp ir ix iy).iffMp hit)

#print axioms minimum_degree_mul
#print axioms minimum_kernel_prime

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
