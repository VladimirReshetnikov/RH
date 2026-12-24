import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableDegreeCut
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableResidues
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableSieve

/-! # The reciprocal sieve after truncating a list of residues

The sieve stores the degree minus two. Compute this term from the
kernel at the reference ideal, using only the retained addresses. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

def degreeTail (b : ClassTable) : PTm 2 :=
  let lift (u : PTm 1) : PTm 2 := inst1 u (var 1)
  monus (kernelDegree (lift b.E) (lift b.A) (lift b.d) b.T b.m) two

theorem degreeTail_at (b : ClassTable) (t : PTm 1) :
    inst2 b.degreeTail t (var 0) = monus (b.degree t) two := by
  simp only [inst2,degreeTail,PTm.subst_monus,InductTactics.subst_two,subst_kernelDegree,
    subst_inst1,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]
  rfl

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N J K r : PTm 1}
  {W : PTm 2} {act : PTm 3}

theorem Valid.boundedSieve (h : b.Valid M x K) (hv : le one b.v ∈ theory M x)
    (res : b.ResidueCover M x K) (length : le J K ∈ theory M x)
    (keep : ∀ t, lt t K ∈ theory M x → le (b.degree t) b.v ∈ theory M x → lt t J ∈ theory M x)
    (action : b.LabelAction M x W N J r act)
    (low : ∀ t, lt t J ∈ theory M x → le two (b.degree t) ∈ theory M x) :
    LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge.productTable M x b.degreeTail W (tableSizes b.E b.e b.d b.D b.v)
      (tableLabels b.E b.e b.d b.D b.v act) b.tableProducts N J r b.limit b.count b.v zero := by
  apply (h.prefix length).productTable hv ((h.covers res).cut h keep) action
  intro t ht
  rw [degreeTail_at]
  ipra_derive [lo := low t ht]
  exact (eq_add_of_le lo).eqTrans (by ipra_ring)

#print axioms degreeTail_at
#print axioms Valid.boundedSieve

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
