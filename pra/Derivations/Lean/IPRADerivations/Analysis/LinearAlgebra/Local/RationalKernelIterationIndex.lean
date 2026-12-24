import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelIterationIdeal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUniformKernelDegree

/-! # Tracking the ideal index at one kernel step

The relative index on the current ideal agrees with the one
on the reference ideal. A skipped address leaves the index unchanged. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels (mem_neg_iff)
open RationalIntegralAdjugate (weight subst_weight)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {N p i j X : PTm 1}

theorem Valid.layer_weight_take (h : b.Valid M x N) (hp : le one p ∈ theory M x)
    (hi : lt i N ∈ theory M x) (eq : (b.modulus i ≐ p) ∈ theory M x) :
    (weight (b.layer p (succ i)) b.d ≐ weight (b.layer p i) b.d * b.degree i) ∈ theory M x := by
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair i hi
  have a := h.layer_full hp (ipra_fact [hi] => le_of_lt hi)
  unfold degree
  ipra_derive [eq,ord := h.ord,a,base := h.ideal,hp,pair]
  ipra_rw [eq] at pair using [subst_kernelPair]
  ipra_rw [layer_take eq,eq] using [subst_weight,subst_kernelDegree]
  have k := kernel_full ord a pair.andE₁ hp
  have inc := (kernel_data ord a pair.andE₁ hp).andE₂.andE₂
  exact (subideal_index k a inc).andE₂.eqSymm.eqTrans
    (congrMul (.eqRefl _) (kernel_degree_uniform ord a base pair))

theorem layer_weight_skip (ne : (b.modulus i ≐ p) ∉ theory M x) :
    (weight (b.layer p (succ i)) b.d ≐ weight (b.layer p i) b.d) ∈ theory M x := by
  ipra_derive [off := mem_neg_iff.mpr ne]
  ipra_rw [layer_skip off] using [subst_weight]

#print axioms Valid.layer_weight_take
#print axioms layer_weight_skip

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
