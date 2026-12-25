import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSampleRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSampleValues

/-! # Computing the coordinate rows for a family of places -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalFunctionalPairing

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)

def realProgram (Z : PTm 3) (d : PTm 1) :=
  realSamples Z (inst1 d (var 1)) (var 0 : PTm 2) (var 1)

def imagProgram (Z : PTm 3) (d : PTm 1) :=
  imagSamples Z (inst1 d (var 1)) (var 0 : PTm 2) (var 1)

@[simp] theorem realProgram_at (Z : PTm 3) (d j : PTm 1) :
    inst2 (realProgram Z d) j (var 0) = realSamples Z d j (var 0) := by
  simp only [inst2,realProgram,subst_realSamples,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

@[simp] theorem imagProgram_at (Z : PTm 3) (d j : PTm 1) :
    inst2 (imagProgram Z d) j (var 0) = imagSamples Z d j (var 0) := by
  simp only [inst2,imagProgram,subst_imagSamples,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,inst1_var]

def sampleProduct (Z : PTm 3) (E d j i k : PTm 1) :=
  productValue E d (realSamples Z d j (var 0)) (imagSamples Z d j (var 0)) i k

theorem samples_bound {M : PRAModel} {x : M.V} {E d Q A H : PTm 1}
    (Z : PTm 3) (j : PTm 1) (hq : le one Q ∈ theory M x)
    (size : ∀ i, lt i d ∈ theory M x → bounded (inst3 Z i j (var 0)) A one ∈ theory M x)
    (prod : ∀ i k, lt i d ∈ theory M x → lt k d ∈ theory M x →
      distanceBounded (sampleProduct Z E d j i k)
        (qmul (inst3 Z i j (var 0)) (inst3 Z k j (var 0))) H Q ∈ theory M x) :
    SampleBounds M x E d (inst2 (realProgram Z d) j (var 0))
      (inst2 (imagProgram Z d) j (var 0)) Q A H := by
  rw [realProgram_at,imagProgram_at]
  refine SampleBounds.of_values (fun i => inst3 Z i j (var 0)) hq ?_ size prod
  exact fun i hi => ipra_fact [hi] => samples_at Z j (var 0) hi

#print axioms realProgram_at
#print axioms imagProgram_at
#print axioms samples_bound

end LeanProofs.IPRA.Analysis.RationalFunctionalPairing
