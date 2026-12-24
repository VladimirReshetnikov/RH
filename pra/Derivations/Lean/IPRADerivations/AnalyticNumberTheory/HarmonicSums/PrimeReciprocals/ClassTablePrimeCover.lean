import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeKernelWitness
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableBoundedSieve

/-! # The reciprocal sieve from a list covering prime kernels

Only multipliers with prime kernel need representatives. The list
may be cut by degree after establishing coverage. Nonvanishing of
its retained multipliers supplies the degree lower bound. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_neg_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalLatticeBox (rectKey)
open RationalStarAlgebraTraceForm (algMul)

def PrimeCover (b : ClassTable) (M : PRAModel) (x : M.V) (K : PTm 1) : Prop :=
  ∀ p T, prime p ∈ theory M x → le p b.v ∈ theory M x → PrimeKernel M x b.E b.d p T →
    ∃ t W, lt t K ∈ theory M x ∧ (b.modulus t ≐ p) ∈ theory M x ∧
      integerRect W b.d one ∈ theory M x ∧
      (rectKey (b.left t) b.d one p ≐ rectKey (algMul b.E b.d T W) b.d one p) ∈ theory M x

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N J K t r : PTm 1}
  {W : PTm 2} {act : PTm 3}

theorem PrimeCover.residues (cover : b.PrimeCover M x K) (ord : orderData b.E b.e b.d b.D ∈ theory M x) :
    b.ResidueCover M x K := by
  intro p Z hp pv iz nz
  have pos := ipra_fact [hp] => le_of_lt hp.andE₁
  obtain ⟨U,iu,k⟩ := prime_kernel_multiple ord pos iz nz
  obtain ⟨t,V,ht,eq,iv,key⟩ := cover p _ hp pv k
  have i := ipra_fact [ord,iu,iv] => integer_product ord.andE₂.andE₁ iu iv
  refine ⟨t,_,ht,eq,i,?_⟩
  ipra_derive [ord,pos,iz,iu,it := k.integral,iv,key]
  exact key.eqTrans (residue_extend ord pos iz iu it iv (.eqRefl _))

theorem Valid.degree_lower (h : b.Valid M x J) (ht : lt t J ∈ theory M x)
    (nz : latticeMem (border (b.modulus t) b.d) b.d (b.left t) ∉ theory M x) :
    le two (b.degree t) ∈ theory M x := by
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  ipra_derive [o := h.ord,a := h.ideal,pair,off := mem_neg_iff.mpr nz]
  have pos := pair.andE₂.andE₂.andE₂.andE₁
  exact le_congr (.eqRefl _) (kernel_degree_uniform o (order_ideal o) a pair)
    (kernel_nonunit o pair.andE₁ pos off)

theorem Valid.primeSieve (h : b.Valid M x K) (hv : le one b.v ∈ theory M x)
    (cover : b.PrimeCover M x K) (length : le J K ∈ theory M x)
    (keep : ∀ t, lt t K ∈ theory M x → le (b.degree t) b.v ∈ theory M x → lt t J ∈ theory M x)
    (action : b.LabelAction M x W N J r act)
    (nonzero : ∀ t, lt t J ∈ theory M x →
      latticeMem (border (b.modulus t) b.d) b.d (b.left t) ∉ theory M x) :
    LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge.productTable M x b.degreeTail W
      (tableSizes b.E b.e b.d b.D b.v) (tableLabels b.E b.e b.d b.D b.v act)
      b.tableProducts N J r b.limit b.count b.v zero :=
  h.boundedSieve hv (cover.residues h.ord) length keep action
    (fun t ht => (h.prefix length).degree_lower ht (nonzero t ht))

#print axioms PrimeCover.residues
#print axioms Valid.degree_lower
#print axioms Valid.primeSieve

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
