import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableFactors

/-! # Recovering the lattice and member at a table index

The relative size of the decoded member is the numerical size used by
the sieve. This lets a factorization argument work directly with an
ideal and a member, independently of the enumeration. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalIntegralBlocks (integerRect)
open RationalCosetCode (latticeMem)
open RationalOrthogonalBasis (vecZero)

def basisAt (b : ClassTable) (l : PTm 1) := classBasis b.d b.D (indexClass b.E b.e b.d b.D b.v l)

def memberAt (b : ClassTable) (l : PTm 1) :=
  blockValue b.e b.d b.D (b.basisAt l) b.v (indexWord b.E b.e b.d b.D b.v l)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N t i l s : PTm 1}

theorem Valid.entry (h : b.Valid M x N) (hl : lt l b.count ∈ theory M x) :
    fullIdeal b.E (b.basisAt l) b.d ∈ theory M x ∧
    integerRect (b.memberAt l) b.d one ∈ theory M x ∧
    latticeMem (b.basisAt l) b.d (b.memberAt l) ∈ theory M x ∧
    neg (vecZero (b.memberAt l) b.d) ∈ theory M x ∧
    (indexSize b.E b.e b.d b.D b.v l ≐ relativeSize b.E (b.basisAt l) b.d (b.memberAt l)) ∈ theory M x ∧
    le (relativeSize b.E (b.basisAt l) b.d (b.memberAt l)) b.v ∈ theory M x := by
  simp only [← mem_and_iff]
  ipra_derive [ord := h.ord,hl]
  ipra_rcases index_entry hl as ⟨on,size,_⟩
  ipra_rcases (classRow_iff _ _ _ _ _ _ _).iffMp on as ⟨hi,hk⟩
  have a := (class_entry ord hi).andE₂.andE₁
  ipra_rcases block_spec ord a hk as ⟨ix,mx,lx,_,upper⟩
  exact ipra_and [a,ix,mx,lx,size,upper]

#print axioms Valid.entry

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
