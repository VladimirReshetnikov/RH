import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIterationIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIterationBound
import IPRADerivations.Foundations.HistogramFiberProduct

/-! # The degree product at one modulus divides the scalar norm

Each prefix product is the index of the corresponding iterated
kernel. That ideal still contains the scaled unit. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_neg_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open LeanProofs.IPRA.Foundations.NaturalHistogram
  (fiberProduct subst_fiberProduct fiberProduct_zero fiberProduct_take fiberProduct_skip)
open RationalCosetCode (weight_id)
open RationalIntegralAdjugate (weight subst_weight)

def degreeProgram (b : ClassTable) : PTm 2 :=
  kernelDegree (inst1 b.E (var 1)) (inst1 b.A (var 1)) (inst1 b.d (var 1)) b.T b.m

theorem degreeProgram_at (b : ClassTable) (i : PTm 1) :
    inst2 b.degreeProgram i (var 0) = b.degree i := by
  simp only [degreeProgram,inst2,subst_kernelDegree,subst_inst1,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]
  rfl

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N p i j X : PTm 1}

theorem Valid.degree_product (h : b.Valid M x N) (hp : le one p ∈ theory M x)
    (hj : le j N ∈ theory M x) :
    (fiberProduct b.m b.degreeProgram j (var 0) p ≐ weight (b.layer p j) b.d) ∈ theory M x := by
  let φ := fiberProduct b.m b.degreeProgram (var 0) (Syn.shift (var 0 : PTm 1)) (Syn.shift p) ≐
    weight (inst2 (b.layers p) (var 0) (Syn.shift (var 0 : PTm 1))) (Syn.shift b.d)
  refine bounded_induction (M := M) (x := x)
    (P := fun i => (fiberProduct b.m b.degreeProgram i (var 0) p ≐ weight (b.layer p i) b.d) ∈ theory M x)
    j (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,Fm.subst_eq,subst_fiberProduct,subst_weight,layer,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · ipra_derive []
    ipra_rw [layer_zero] using [subst_weight]
    exact (fiberProduct_zero _ _ _ _).eqTrans (weight_id _).eqSymm
  · intro i hi ih
    by_cases eq : (b.modulus i ≐ p) ∈ theory M x
    · have inside := ipra_fact [hi,hj] => lt_of_lt_of_le hi hj
      ipra_derive [ih,eq,step := h.layer_weight_take hp inside eq]
      have hit := fiberProduct_take b.degreeProgram eq
      rw [degreeProgram_at] at hit
      exact ipra_chain [hit,congrMul ih (.eqRefl _),step.eqSymm]
    · ipra_derive [ih,ne := mem_neg_iff.mpr eq,skip := layer_weight_skip eq]
      exact ipra_chain [fiberProduct_skip b.degreeProgram ne,ih,skip.eqSymm]

theorem Valid.degree_product_dvd (h : b.Valid M x N) (hp : le one p ∈ theory M x)
    (hj : le j N ∈ theory M x) :
    dvd (fiberProduct b.m b.degreeProgram j (var 0) p) (pw p b.d) ∈ theory M x := by
  ipra_derive [eq := h.degree_product hp hj,div := h.layer_weight_dvd hp hj]
  ipra_rw [eq]
  exact div

#print axioms degreeProgram_at
#print axioms Valid.degree_product
#print axioms Valid.degree_product_dvd

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
