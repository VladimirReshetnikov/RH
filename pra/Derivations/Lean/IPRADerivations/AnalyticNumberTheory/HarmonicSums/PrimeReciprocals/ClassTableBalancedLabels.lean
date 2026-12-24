import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassFamily
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskedBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskedTotal
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableMaskedThreshold
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SurfaceScaledLabelEstimate

/-! # Scaled label estimates from balance on the active classes

For a fixed output label, only the number of active classes
sending each input to it has to agree. Their lattice counts
can differ. The same bound works for every table cutoff. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge (scaledLabelLattices labelColumn)

def balanced (M : PRAModel) (x : M.V) (E e d D r : PTm 1) (act : PTm 3) : Prop :=
  ∀ i j, lt i r ∈ theory M x → lt j r ∈ theory M x →
    ((ClassMask.mk E e d D (labelColumn act zero) i).count ≐
      (ClassMask.mk E e d D (labelColumn act j) i).count) ∈ theory M x

variable {M : PRAModel} {x : M.V} {E e d D r : PTm 1} {act : PTm 3}

theorem balanced.lattices (h : balanced M x E e d D r act)
    (ord : orderData E e d D ∈ theory M x) (v : PTm 1) :
    scaledLabelLattices M x (tableSizes E e d D v) (tableLabels E e d D v act)
      r (rowTotal E e d D v v) (classSurfaceCost e d D) d := by
  intro i hi l _ t ht early
  rw [tableSizes_at] at early
  have tv := ipra_fact [early] => le_trans (le_of_lt early) (padded_le E e d D v l)
  let u := ClassMask.mk E e d D (labelColumn act zero) i
  have cap : le u.count (classLimit d D) ∈ theory M x := by
    ipra_derive []
    exact count_bound u
  refine class_family ord ht cap ?_
  rintro _ ⟨_,⟨j,hj,rfl⟩,rfl⟩
  let w := ClassMask.mk E e d D (labelColumn act j) i
  refine w.partition ?_ (h i j hi hj)
  exact ipra_fact [a := masked_threshold (M := M) (x := x) E e d D v t i j act,
    b := total (u := w) ord tv] => a.eqTrans b

#print axioms balanced.lattices

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassMask
