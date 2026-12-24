import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComaximalKernels
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealKernelTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealRowImage

/-! # A comaximal divisibility test is unchanged on an occupied product row

The source representative is homothetic to the T-kernel in A.
Transport the S-test, remove the extra T-condition using the split
of the identity, then pass to the selected generator of the row. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)

variable {Γ : List (Fm PTm 1)} {E e d D A B T m S n U V R W v i : PTm 1}

theorem push_earlier (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (is' : Γ ⊢[PRAAx] integerRect S d one) (hn : Γ ⊢[PRAAx] le one n)
    (sep : Γ ⊢[PRAAx] separates E e d T m S n U V R W)
    (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D (idealKernel E A d T m) B ≐ one)
    (hi : Γ ⊢[PRAAx] occupied E e d D B v i)
    (small : Γ ⊢[PRAAx] le (relativeIndex A (idealKernel E A d T m) d * blockSize E e d D B v i) v) :
    let K := idealKernel E A d T m
    let j := pushRow E e d D K B A v i
    Γ ⊢[PRAAx] Fm.iff (latticeMem (idealKernel E A d S n) d (blockValue e d D A v j))
      (latticeMem (idealKernel E B d S n) d (blockValue e d D B v i)) := by
  have p := kernel_full ord a it hm
  have inc := (kernel_data ord a it hm).andE₂.andE₂
  ipra_rcases push_row ord p b hit a inc hi small as ⟨hj,_,same,_⟩
  ipra_rcases block_spec ord b hi as ⟨ix,mx,lx,_,_⟩
  ipra_rcases block_spec ord a hj as ⟨iz,_,lz,_,_⟩
  ipra_rcases send_member ord p b hit ix mx lx as ⟨iy,my,ly,_,_⟩
  have transfer := send_kernel ord p b hit is' hn ix mx
  have restrict := kernel_restrict_iff ord a it hm is' hn sep iy my
  have select := ideal_mem_iff ord (kernel_full ord a is' hn) iy ly iz lz same
  exact (transfer.iffTrans (restrict.iffTrans select)).iffSymm

#print axioms push_earlier

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
