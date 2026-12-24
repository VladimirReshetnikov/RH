import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableCoverage
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableProductStep
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableLabelAction

/-! # The reciprocal sieve on the indexed ideal rows

The unit, padded sizes, division tests and products are fixed by the
order and kernel programs. Coverage concerns ordinary ideal members.
All permutation hypotheses refer to class addresses. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge (productTable)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N J r l j : PTm 1}
  {g W : PTm 2} {act : PTm 3}

theorem Valid.productTable (h : b.Valid M x J) (hv : le one b.v ∈ theory M x)
    (cover : b.Covers M x J) (action : b.LabelAction M x W N J r act)
    (degrees : ∀ t, lt t J ∈ theory M x →
      (b.degree t ≐ succ (succ (inst2 g t (var 0)))) ∈ theory M x) :
    productTable M x g W (tableSizes b.E b.e b.d b.D b.v) (tableLabels b.E b.e b.d b.D b.v act)
      b.tableProducts N J r b.limit b.count b.v zero := by
  obtain ⟨occupied,size,_⟩ := h.unit hv
  refine ⟨h.length, fun l _ _ hj => action.row_range l hj, occupied, size,
    fun _ hj => action.fixes h hv hj, fun _ hl ne => h.coverage cover hl ne, ?_⟩
  intro t ht
  obtain ⟨p,back,z,perm,move,fixed⟩ := action.factors t ht
  exact ⟨p,back,z,perm,h.productStep ht (degrees t ht) move,fixed⟩

#print axioms Valid.productTable

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
