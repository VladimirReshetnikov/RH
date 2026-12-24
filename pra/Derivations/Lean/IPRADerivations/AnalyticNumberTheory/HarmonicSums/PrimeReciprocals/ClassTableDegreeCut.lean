import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableCoverage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUniformKernelDegree

/-! # Cutting the list at the degree bound

The degree of every factor detected at X divides the relative size
of X. Thus a prefix retaining the factors of degree at most v
still covers the same eligible members. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {J K t A X : PTm 1}

theorem Valid.prefix (h : b.Valid M x K) (length : le J K ∈ theory M x) :
    b.Valid M x J := by
  have incl (s) (hs : lt s J ∈ theory M x) : lt s K ∈ theory M x :=
    ipra_fact [hs,length] => lt_of_lt_of_le hs length
  exact ⟨h.ord,h.ideal,h.capacity,fun s hs => h.pair s (incl s hs),
    fun s i hs => h.separate s i (incl s hs)⟩

theorem Valid.degree_dvd (h : b.Valid M x K) (ht : lt t K ∈ theory M x)
    (a : fullIdeal b.E A b.d ∈ theory M x) (ix : integerRect X b.d one ∈ theory M x)
    (hit : latticeMem (idealKernel b.E A b.d (b.left t) (b.modulus t)) b.d X ∈ theory M x) :
    dvd (b.degree t) (relativeSize b.E A b.d X) ∈ theory M x := by
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  ipra_derive [o := h.ord,r := h.ideal,a,ix,hit,pair]
  have it := pair.andE₁
  have hm := pair.andE₂.andE₂.andE₂.andE₁
  have k := kernel_full o a it hm
  have inc := (kernel_data o a it hm).andE₂.andE₂
  have size := (subideal_member o k a inc ix hit).andE₂
  exact dvd_congr_left (kernel_degree_uniform o a r pair) (dvd_of_multiple size)

theorem Covers.cut (cover : b.Covers M x K) (h : b.Valid M x K)
    (keep : ∀ t, lt t K ∈ theory M x → le (b.degree t) b.v ∈ theory M x → lt t J ∈ theory M x) :
    b.Covers M x J := by
  intro A X a ix mx live low high
  obtain ⟨t,ht,hit⟩ := cover A X a ix mx live low high
  refine ⟨t,keep t ht ?_,hit⟩
  ipra_derive [d := h.degree_dvd ht a ix hit,low,high]
  exact le_trans (dvd_le_of_pos d (Common.pos_of_one_le (le_trans Common.one_le_two low))) high

#print axioms Valid.prefix
#print axioms Valid.degree_dvd
#print axioms Covers.cut

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
