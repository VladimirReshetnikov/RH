import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableEntry
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableUnit
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableMultiples

/-! # Coverage by kernels at relative sizes from two to the cutoff

It suffices to find a factor of each eligible member. Division then
supplies the required source row, without a search over table entries. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.HarmonicUpper.Division (multiple)
open RationalIntegralBlocks (integerRect)
open RationalCosetCode (latticeMem)
open RationalOrthogonalBasis (vecZero)

def Covers (b : ClassTable) (M : PRAModel) (x : M.V) (N : PTm 1) : Prop :=
  ∀ A X, fullIdeal b.E A b.d ∈ theory M x → integerRect X b.d one ∈ theory M x →
    latticeMem A b.d X ∈ theory M x → neg (vecZero X b.d) ∈ theory M x →
    le two (relativeSize b.E A b.d X) ∈ theory M x →
    le (relativeSize b.E A b.d X) b.v ∈ theory M x →
    ∃ t, lt t N ∈ theory M x ∧
      latticeMem (idealKernel b.E A b.d (b.left t) (b.modulus t)) b.d X ∈ theory M x

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N t i l s : PTm 1}

theorem Valid.coverage (h : b.Valid M x N) (cover : b.Covers M x N)
    (hl : lt l b.count ∈ theory M x) (ne : (l ≐ zero) ∉ theory M x) :
    ∃ t, lt t N ∈ theory M x ∧ multiple M x b.tableProducts b.limit t l := by
  obtain ⟨a,ix,mx,lx,size,hi⟩ := h.entry hl
  have lo := ipra_fact [h2 := h.nonunit hl ne,size] => le_congr (.eqRefl two) size h2
  obtain ⟨t,ht,test⟩ := cover _ _ a ix mx lx lo hi
  exact ⟨t,ht,(h.multiple_iff ht hl).mpr test⟩

#print axioms Valid.coverage

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
