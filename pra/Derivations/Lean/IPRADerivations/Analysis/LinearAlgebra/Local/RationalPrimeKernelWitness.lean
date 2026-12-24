import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernel

/-! # Every nonzero residue has a multiple with prime kernel

The multiplier is the decoded output of a bounded search. The
cancellation law is stated for arbitrary columns of the generated
model, so it also applies to columns chosen by later searches. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (readRect readRect_integer)
open RationalMatrixAlgebra (identityMat)
open RationalStarAlgebraTraceForm (algMul)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_neg_iff mem_and_iff)

structure PrimeKernel (M : PRAModel) (x : M.V) (E d p T : PTm 1) : Prop where
  integral : integerRect T d one ∈ theory M x
  nonzero : latticeMem (border p d) d T ∉ theory M x
  cancel : ∀ X Y, integerRect X d one ∈ theory M x → integerRect Y d one ∈ theory M x →
    latticeMem (idealKernel E (identityMat d) d T p) d X ∉ theory M x →
    latticeMem (idealKernel E (identityMat d) d T p) d (algMul E d X Y) ∈ theory M x →
    latticeMem (idealKernel E (identityMat d) d T p) d Y ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e d D p Z T : PTm 1}

theorem PrimeKernel.proper (k : PrimeKernel M x E d p T) (ord : orderData E e d D ∈ theory M x)
    (hp : le one p ∈ theory M x) :
    latticeMem (idealKernel E (identityMat d) d T p) d e ∉ theory M x := by
  intro hit
  apply k.nonzero
  ipra_derive [ord,hp,it := k.integral,hit]
  have ie := ord.andE₂.andE₂.andE₁
  exact residue_equal ord.andE₂.andE₂.andE₂.andE₂ hp (integer_product ord.andE₂.andE₁ it ie)
    it (unit_multiple_key ord hp it) ((order_kernel_iff ord hp it ie).iffMp hit)

theorem prime_kernel_multiple (ord : orderData E e d D ∈ theory M x)
    (hp : le one p ∈ theory M x) (iz : integerRect Z d one ∈ theory M x)
    (nz : latticeMem (border p d) d Z ∉ theory M x) :
    ∃ U, integerRect U d one ∈ theory M x ∧ PrimeKernel M x E d p (algMul E d Z U) := by
  have off := mem_neg_iff.mpr nz
  have r := ipra_fact [ord,hp,iz,off] => residue_minimum ord hp iz off
  obtain ⟨ir,nr⟩ := mem_and_iff.mp r
  refine ⟨readRect p d one (residueIndex E e d p Z),?_,ir,mem_neg_iff.mp nr,?_⟩
  · ipra_derive []
    exact readRect_integer _ _ _ _
  · intro X Y ix iy out hit
    ipra_derive [ord,hp,iz,off,ix,iy,no := mem_neg_iff.mpr out,hit]
    exact minimum_kernel_prime ord hp iz off ix iy no hit

#print axioms PrimeKernel.proper
#print axioms prime_kernel_multiple

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
