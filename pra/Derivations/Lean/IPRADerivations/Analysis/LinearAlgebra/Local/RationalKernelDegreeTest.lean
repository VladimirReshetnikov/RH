import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelColumnsTest

/-! # Testing a prime kernel by the indices of its residue multiples

Cancellation forces every nonzero multiple to have the original kernel.
Conversely, a bounded test on the indices rules out strict enlargement
of the kernel for any integral multiplier. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff mem_neg_iff mem_iff_iff)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (readRect readRect_integer rectKey_lt)
open RationalMatrixAlgebra (identityMat)

variable {M : PRAModel} {x : M.V} {E e d D p T : PTm 1}

theorem primeKernel_iff_degree (ord : orderData E e d D ∈ theory M x)
    (hp : le one p ∈ theory M x) (it : integerRect T d one ∈ theory M x)
    (nz : latticeMem (border p d) d T ∉ theory M x) :
    PrimeKernel M x E d p T ↔
      ∀ j, lt j (pw (pw p one) d) ∈ theory M x →
        (residueFlag (residueCandidate E d p T j) d p ≐ zero) ∉ theory M x →
        le (kernelDegree E (identityMat d) d T p)
          (kernelDegree E (identityMat d) d (residueCandidate E d p T j) p) ∈ theory M x := by
  constructor
  · intro k j _ active
    have iu : integerRect (readRect p d one j) d one ∈ theory M x := by
      ipra_derive []
      exact readRect_integer _ _ _ _
    have ir := ipra_fact [ord,it,iu] => integer_product ord.andE₂.andE₁ it iu
    have off := (mem_iff_iff.mp (ipra_fact [ord,hp,ir] =>
      residueFlag_iff ord.andE₂.andE₂.andE₂.andE₂ hp ir)).mp (mem_neg_iff.mpr active)
    have test := mem_iff_iff.mp (ipra_fact [ord,hp,it,iu] => order_kernel_iff ord hp it iu)
    have inc : KernelLE M x E d p (residueCandidate E d p T j) T := by
      intro Y iy ry
      refine k.cancel _ Y iu iy (fun hit => mem_neg_iff.mp off (test.mp hit)) ?_
      ipra_derive [ord,hp,it,iu,iy,ry]
      exact (kernel_reassociate ord hp it iu iy).iffMpr ry
    ipra_derive [ord,hp,it,ir,cols := (kernelLE_iff ord hp ir it).mp inc]
    exact kernel_degree_le ord (order_ideal ord) it ir hp cols
  intro rows
  refine ⟨it,nz,?_⟩
  intro X Y ix iy out hit
  have test := mem_iff_iff.mp (ipra_fact [ord,hp,it,ix] => order_kernel_iff ord hp it ix)
  have off := mem_neg_iff.mpr (mt test.mpr out)
  have ia := ipra_fact [ord,it,ix] => integer_product ord.andE₂.andE₁ it ix
  have trial := ipra_fact [ord,hp,it,ix,ia,off] => residue_trial ord hp it ix ia (.eqRefl _) off
  obtain ⟨active,score⟩ := mem_and_iff.mp trial
  rw [residueActive_at] at active
  rw [residueScore_at] at score
  have bound := ipra_fact [hp] => rectKey_lt X d one hp
  have lower := rows _ bound (mem_neg_iff.mp active)
  ipra_derive [ord,hp,it,ix,iy,ia,hit,lower,score]
  have a := order_ideal ord
  have inc := kernel_columns_multiple ord a hp ia it ix (.eqRefl _)
  exact kernel_reverse_member ord a ia it hp inc (le_congr (.eqRefl _) score lower) iy
    ((kernel_reassociate ord hp it ix iy).iffMp hit)

#print axioms primeKernel_iff_degree

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
