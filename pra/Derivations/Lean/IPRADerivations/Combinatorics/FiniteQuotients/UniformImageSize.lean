import IPRADerivations.Foundations.FiniteLargestFiber
import IPRADerivations.Foundations.GeneratedModels.BoundedInjections
import IPRADerivations.Foundations.GeneratedModels.SumScale

/-! # Uniform nonempty fibers at a point of a PRA model

Count only the labels with a preimage. The uniformity assumption
is indexed by inputs, so it need not decide which labels occur. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.UniformFiberCardinality

open_ipra
open LeanProofs.IPRA.Foundations
open BoundedInverse (boundedInto)
open BoundedReflection (sgB inst2_sgB)
open FilteredEnumeration (rank)
open FiniteLargestFiber
open GeneratedModels (theory mem_and_iff mem_or_iff of_derivation sum_scale_model)
open ModelCompleteness (PRAModel)

def frequencies (F : PTm 2) : PTm 2 := pB (eqb (inst2 F (var 0) (var 2)) (var 1))

def imageSize (F : PTm 2) (N K y : PTm 1) : PTm 1 :=
  rank (frequencies F) K (pairT N y)

variable {M : PRAModel} {z : M.V} {F : PTm 2} {N K y h : PTm 1}

theorem count_of_uniform_image
    (same : ∀ i, lt i N ∈ theory M z → (count F N y (inst2 F i y) ≐ h) ∈ theory M z)
    (j : PTm 1) :
    (count F N y j ≐ h * Signum.sg (count F N y j)) ∈ theory M z := by
  rcases mem_or_iff.mp (of_derivation (M := M) (x := z) .nil
    (zero_or_succ (count F N y j))) with miss | hit
  · ipra_derive [miss]
    have off := (Common.congrSg miss).eqTrans Signum.sg_zero
    exact miss.eqTrans ((congrMul (.eqRefl h) off).eqTrans (mul_zero h)).eqSymm
  have pos := ipra_fact [hit] => Order.zero_lt_of_eq_succ hit
  obtain ⟨hi,e⟩ := mem_and_iff.mp (ipra_fact [pos] => ClassList.member F N y j zero pos)
  ipra_derive [hit,e,c := same _ hi]
  ipra_rw [e] at c using [subst_count]
  have on := (Common.congrSg hit).eqTrans (Signum.sg_succ _)
  exact c.eqTrans ((congrMul (.eqRefl h) on).eqTrans (Common.mul_one_right h)).eqSymm

theorem size_of_uniform_image (ran : boundedInto F N K y ∈ theory M z)
    (same : ∀ i, lt i N ∈ theory M z → (count F N y (inst2 F i y) ≐ h) ∈ theory M z) :
    (N ≐ h * imageSize F N K y) ∈ theory M z := by
  have scale := sum_scale_model (M := M) (x := z) (frequencies F) (sgB (frequencies F))
    K (pairT N y) (pairT N y) h (by
      intro j _
      rw [inst2_sgB]
      exact count_of_uniform_image same j)
  ipra_derive [ran,scale]
  exact (class_counts_total F N K y ran).eqSymm.eqTrans scale

#print axioms count_of_uniform_image
#print axioms size_of_uniform_image

end LeanProofs.IPRA.Combinatorics.UniformFiberCardinality
