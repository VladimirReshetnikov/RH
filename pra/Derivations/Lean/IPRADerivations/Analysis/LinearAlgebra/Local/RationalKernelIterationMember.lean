import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIterationIdeal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest

/-! # Carrying a column through the matching kernel steps

Membership is quantifier free. The step only needs a proof at
addresses with the specified modulus. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_neg_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalIntegralBlocks (integerRect)
open RationalCosetCode (latticeMem subst_latticeMem)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N p i j X : PTm 1}

theorem layer_member (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (ix : integerRect X b.d one ∈ theory M x)
    (step : ∀ i, lt i j ∈ theory M x → (b.modulus i ≐ p) ∈ theory M x →
      latticeMem (b.layer p i) b.d X ∈ theory M x →
      latticeMem (idealKernel b.E (b.layer p i) b.d (b.left i) p) b.d X ∈ theory M x) :
    latticeMem (b.layer p j) b.d X ∈ theory M x := by
  let φ := latticeMem (inst2 (b.layers p) (var 0) (Syn.shift (var 0 : PTm 1))) (Syn.shift b.d) (Syn.shift X)
  refine bounded_induction (M := M) (x := x)
    (P := fun i => latticeMem (b.layer p i) b.d X ∈ theory M x)
    j (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,layer,subst_latticeMem,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · ipra_derive [ord,ix]
    ipra_rw [layer_zero] using [subst_latticeMem]
    exact order_member ord ix
  · intro i hi mem
    by_cases eq : (b.modulus i ≐ p) ∈ theory M x
    · ipra_derive [eq,hit := step i hi eq mem]
      ipra_rw [layer_take eq] using [subst_latticeMem]
      exact hit
    · ipra_derive [ne := mem_neg_iff.mpr eq,mem]
      ipra_rw [layer_skip ne] using [subst_latticeMem]
      exact mem

#print axioms layer_member

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
