import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassSeed
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableCountInvariant

/-! # Balance on the image of the active labels

A single sufficiently wide table sees every active address. This
supplies a row for each input, independently of the output being counted. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B J : PTm 1} {W : PTm 2}
  {N r t z a : PTm 1} {act : PTm 3} {p : PTm 2}
open ClassMask (labelCount_at)

def OntoLabels (b : ClassTable) (M : PRAModel) (x : M.V) (r : PTm 1) (act : PTm 3) : Prop :=
  ∀ j, lt j r ∈ theory M x → ∃ a, (classBit b.E b.e b.d b.D a ≐ one) ∈ theory M x ∧
    (inst3 act a zero (var 0) ≐ j) ∈ theory M x

theorem LabelAction.balanced (ac : b.LabelAction M x W N J r act)
    (h : b.Valid M x J) (desc : b.Predecessors M x J)
    (sym : b.SymmetricLabels M x act) (rank : lt zero r ∈ theory M x)
    (hv : le one b.v ∈ theory M x)
    (wide : le (pw (classBound b.d b.D) b.d) b.v ∈ theory M x)
    (onto : b.OntoLabels M x r act) :
    ClassMask.balanced M x b.E b.e b.d b.D r act := by
  intro i j _ hj
  obtain ⟨u,on,read⟩ := onto j hj
  have hit := ipra_fact [ord := h.ord,on,wide] => class_seed ord on wide
  have eq := ac.row_count h desc sym rank hv i _ (ipra_fact [hit] => hit.andE₁)
  rw [tableLabels_at] at eq
  ipra_derive [eq,addr := ipra_fact [hit] => hit.andE₂,read]
  ipra_rw [addr,read] at eq using [subst_inst2,subst_inst3]
  exact ipra_chain [(labelCount_at _ _ _ _ _ _ _).eqSymm,eq,labelCount_at _ _ _ _ _ _ _]

#print axioms LabelAction.balanced

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
