import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableLabelAction
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableShiftCounts

/-! # Symmetric labels preserve counts along one factor

Moving the address on either side of a symmetric pair gives the same
output. Reindexing the active addresses then preserves multiplicities. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B J : PTm 1} {W : PTm 2}
  {N r t z a : PTm 1} {act : PTm 3} {p : PTm 2}
open ClassMask (labelCount count_shift)

def SymmetricLabels (b : ClassTable) (M : PRAModel) (x : M.V) (act : PTm 3) : Prop :=
  ∀ a u, (classBit b.E b.e b.d b.D a ≐ one) ∈ theory M x →
    (classBit b.E b.e b.d b.D u ≐ one) ∈ theory M x →
    (inst3 act u (inst3 act a zero (var 0)) (var 0) ≐
      inst3 act a (inst3 act u zero (var 0)) (var 0)) ∈ theory M x

theorem LabelAction.shift_count (ac : b.LabelAction M x W N J r act)
    (h : b.Valid M x J) (sym : b.SymmetricLabels M x act)
    (rank : lt zero r ∈ theory M x) (ht : lt t J ∈ theory M x)
    (move : b.Acts M x t r act p z) (on : (classBit b.E b.e b.d b.D a ≐ one) ∈ theory M x)
    (i : PTm 1) :
    (inst2 (labelCount b.E b.e b.d b.D act i) (inst3 act a zero (var 0)) (var 0) ≐
      inst2 (labelCount b.E b.e b.d b.D act i)
        (inst2 p (inst3 act a zero (var 0)) z) (var 0)) ∈ theory M x := by
  obtain ⟨_,_,_,_,_,pair⟩ := h.pair t ht
  have rev := ipra_fact [ord := h.ord,pair] => kernelPair_swap ord.andE₁.andE₁ pair
  have active := ipra_fact [ord := h.ord,rev,on] => (kernel_permutation ord rev on).andE₂.andE₁
  refine count_shift h.ord rev ?_ i
  intro u hu
  ipra_derive [l := move u _ hu (ac.range a _ rank),s := sym a u on hu,
    rgt := move a _ on (ac.range u _ rank),v := sym _ u active hu,step := move a _ on rank]
  ipra_rw [s] at l using [subst_inst2]
  ipra_rw [step] at v using [subst_inst3]
  exact ipra_chain [l,rgt.eqSymm,v.eqSymm]

#print axioms LabelAction.shift_count

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
