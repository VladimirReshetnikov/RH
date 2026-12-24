import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClassSeed
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableAddressStep
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableAction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTableUnit
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableFactorInduction
import IPRADerivations.Core.ClockedDescent

/-! # Induction on active classes via a covering table

Pull a quantifier-free predicate back to occupied rows and descend
by their factors. A seed for each class removes the row parameter. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B J : PTm 1}
open LeanProofs.IPRA.Foundations.GeneratedModels.TermHull (BoundedTest)

theorem Valid.address_induction (h : b.Valid M x J) (desc : b.Predecessors M x J)
    (hv : le one b.v ∈ theory M x) (wide : le (pw (classBound b.d b.D) b.d) b.v ∈ theory M x)
    {P : PTm 1 → Prop} {φ : Fm PTm 2} (q : φ.QF)
    (read : ∀ a, φ.subst (Syn.inst a) ∈ theory M x ↔ P a) (base : P b.principal)
    (advance : ∀ t a, lt t J ∈ theory M x → (classBit b.E b.e b.d b.D a ≐ one) ∈ theory M x →
      P a → P (b.step t a)) :
    ∀ a, (classBit b.E b.e b.d b.D a ≐ one) ∈ theory M x → P a := by
  have transfer {a u : PTm 1} (eq : (a ≐ u) ∈ theory M x) (p : P u) : P a := by
    apply (read a).mp
    ipra_derive [eq,prior := (read u).mpr p]
    refine Prf.eqSubst φ (Syn.inst u) (Syn.inst a) ?_ prior
    intro i
    cases i using Fin.cases
    · exact eq.eqSymm
    · exact .eqRefl _
  let addr := indexClass (Syn.shift b.E) (Syn.shift b.e) (Syn.shift b.d)
    (Syn.shift b.D) (Syn.shift b.v) (var 0)
  let σ : Fin 2 → PTm 2 := ![addr,Syn.shift (var 0 : PTm 1)]
  suffices row : ∀ l, lt l b.count ∈ theory M x → P (b.address l) by
    intro a on
    have hit := ipra_fact [ord := h.ord,on,wide] => class_seed ord on wide
    exact transfer (ipra_fact [hit] => hit.andE₂.eqSymm) (row _ (ipra_fact [hit] => hit.andE₁))
  refine desc.induction (P := fun l => P (b.address l))
    (BoundedTest.qf (LeanProofs.IPRA.ClockedDescent.subst_QF' q σ)) ?_
    (transfer (h.unit hv).2.2 base) ?_
  · intro l
    rw [Fm.subst_subst,← read]
    have eq : (fun i => Syn.subst (Syn.inst l) (σ i)) = Syn.inst (b.address l) := by
      funext i
      fin_cases i
      · change Syn.subst (Syn.inst l) addr = b.address l
        simp only [addr,address,subst_indexClass,
          Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
      · exact Syn.subst_inst_shift _ _
    rw [eq]
  · intro l t s hl ht hs eq prior
    have on := h.active (l := s) (ipra_fact [hs,hl] => lt_of_lt_of_le hs (le_of_lt hl))
    exact transfer (h.address_step ht hl eq) (advance t _ ht on prior)

#print axioms Valid.address_induction

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
