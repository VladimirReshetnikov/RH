import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldGap

/-! A failure of the domain test forces one nontrivial shorter polynomial to become arbitrarily small along every tail of the chosen root family. This needs no Cauchy hypothesis and applies to the raw first label. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSource (radius)
open TerminalQuotientDomain (domain)

variable {M : PRAModel} {x : M.V}

def Obstruction (Ω : Set (Fm PTm 1)) (P m R : PTm 1) (z : PTm 1 → PTm 1) :=
  ∃ A : PTm 1, nontrivial A m Ω ∧
    ∀ D : PTm 1, le one D ∈ Ω → ∀ u : PTm 1,
      ∃ v : PTm 1, le u v ∈ Ω ∧ common Ω P m A R D (z v)

theorem obstruction_iff (g : Generated M x) {P m R : PTm 1} {z : PTm 1 → PTm 1}
    (hm : le one m ∈ theory M x) (root : Root (theory M x) P m R z) :
    Obstruction (theory M x) P m R z ↔ domain (rows (normalized P m) m) m ∉ theory M x := by
  constructor
  · rintro ⟨A,ha,h⟩ hd
    obtain ⟨D,d,no⟩ := gap_of_domain g R hm hd A ha
    obtain ⟨v,_,both⟩ := h D d zero
    exact no _ both
  · intro hd
    have miss : ¬ Separated (theory M x) m z := fun e => hd ((domain_iff_separated g hm root).mpr e)
    rw [Separated,not_forall] at miss
    obtain ⟨A,bad⟩ := miss
    obtain ⟨ha,ne⟩ := Classical.not_imp.mp bad
    refine ⟨A,ha,?_⟩
    intro D d u
    by_contra none
    obtain ⟨t,tail⟩ := (root D d).above u
    refine ne ⟨D,d,t,?_⟩
    intro v hv
    obtain ⟨hu,hz,hf⟩ := tail v hv
    exact not_small fun b => none ⟨v,hu,hz,hf,b⟩

theorem first_obstruction (g : Generated M x) (P m : PTm 1) (hm : le one m ∈ theory M x) :
    Obstruction (theory M x) P m (radius P m) (sample P m (fun _ => zero)) ↔
      domain (rows (normalized P m) m) m ∉ theory M x :=
  obstruction_iff g hm (first_root P m hm)

#print axioms obstruction_iff
#print axioms first_obstruction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
