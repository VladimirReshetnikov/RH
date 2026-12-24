import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIteration
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableFactors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderIdeal
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Each stage of the kernel iteration is a full ideal

Use the bounded test for integrality, positive index and stability
to induct on the length of the prefix. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_neg_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (bounded_induction BoundedTest)
open RationalIntegralBlocks (integerRect)

ipra_bounded fullIdeal (E A d) as fullSyntax full_formula using [stable_formula]

theorem bounded_fullIdeal {n : ℕ} (E A d : PTm n) : BoundedTest (fullIdeal E A d) := by
  refine ⟨fullSyntax E A d,fun _ _ => ?_⟩
  rw [full_formula]

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N p i j X : PTm 1}

theorem Valid.left_integral (h : b.Valid M x N) (hi : lt i N ∈ theory M x) :
    integerRect (b.left i) b.d one ∈ theory M x := by
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair i hi
  exact ipra_fact [pair] => pair.andE₁

theorem Valid.layer_full (h : b.Valid M x N) (hp : le one p ∈ theory M x)
    (hj : le j N ∈ theory M x) : fullIdeal b.E (b.layer p j) b.d ∈ theory M x := by
  refine bounded_induction (M := M) (x := x)
    (P := fun i => fullIdeal b.E (b.layer p i) b.d ∈ theory M x)
    j (bounded_fullIdeal (Syn.shift b.E) (inst2 (b.layers p) (var 0) (Syn.shift (var 0 : PTm 1))) (Syn.shift b.d)) ?_ ?_ ?_
  · intro i
    simp only [layer,subst_fullIdeal,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · ipra_derive [ord := h.ord]
    ipra_rw [layer_zero] using [subst_fullIdeal]
    exact order_ideal ord
  · intro i hi a
    by_cases eq : (b.modulus i ≐ p) ∈ theory M x
    · have inside := ipra_fact [hi,hj] => lt_of_lt_of_le hi hj
      ipra_derive [eq,ord := h.ord,a,it := h.left_integral inside,hp]
      ipra_rw [layer_take eq] using [subst_fullIdeal]
      exact kernel_full ord a it hp
    · ipra_derive [ne := mem_neg_iff.mpr eq,a]
      ipra_rw [layer_skip ne] using [subst_fullIdeal]
      exact a

#print axioms full_formula
#print axioms bounded_fullIdeal
#print axioms Valid.left_integral
#print axioms Valid.layer_full

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
