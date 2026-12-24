import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAnnihilatorMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealFactor
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableCoverage

/-! # Covering ideal members by a list of residues

The test on the list only concerns multiplication in the order modulo
each prime up to the cutoff. Neither an ideal basis nor a selected row
occurs in the test. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalIntegralBlocks (integerRect)
open RationalBorderScale (border)
open RationalCosetCode (latticeMem subst_latticeMem)
open RationalLatticeBox (rectKey)
open RationalStarAlgebraTraceForm (algMul)

def ResidueCover (b : ClassTable) (M : PRAModel) (x : M.V) (J : PTm 1) : Prop :=
  ∀ p Z, prime p ∈ theory M x → le p b.v ∈ theory M x →
    integerRect Z b.d one ∈ theory M x → latticeMem (border p b.d) b.d Z ∉ theory M x →
    ∃ t U, lt t J ∈ theory M x ∧ (b.modulus t ≐ p) ∈ theory M x ∧
      integerRect U b.d one ∈ theory M x ∧
      (rectKey (b.left t) b.d one p ≐ rectKey (algMul b.E b.d Z U) b.d one p) ∈ theory M x

variable {b : ClassTable} {M : PRAModel} {x : M.V} {J : PTm 1}

theorem Valid.covers (h : b.Valid M x J) (res : b.ResidueCover M x J) :
    b.Covers M x J := by
  intro A X a ix mx _ low high
  obtain ⟨p,Z,hp,pv,_,iz,nz,mz⟩ := ideal_factor_witness h.ord a ix mx low high
  obtain ⟨t,U,ht,eq,iu,key⟩ := res p Z hp pv iz nz
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  refine ⟨t,ht,?_⟩
  ipra_derive [o := h.ord,a,ix,hp,iz,mz,eq,iu,key,pair]
  ipra_rw [eq] using [subst_latticeMem,subst_idealKernel]
  exact kernel_congr_multiple o a iz (le_of_lt hp.andE₁) ix mz pair.andE₁ iu key

#print axioms Valid.covers

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
