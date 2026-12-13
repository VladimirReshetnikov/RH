import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldObstruction

/-! Pass from cofinal failure to an actual relation tending to zero by choosing one finer label-zero sample at every precision. Thus the universal minimality criterion needs no coherence between observations. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open GaussianRationalHorner (evaluate qzero)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open RationalGaussianEmbedding (embed)
open TerminalEulerQuotient (original)
open GaussianCoefficientNameBounds (bounded_radius_mono_den)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalLatticeSource (radius)
open TerminalQuotientDomain (domain)

variable {M : PRAModel} {x : M.V}

private theorem loosen {d u q : PTm 1} (hd : le one d ∈ theory M x)
    (hu : le d u ∈ theory M x) (e : bounded q one (succ u) ∈ theory M x) :
    bounded q one d ∈ theory M x := by
  let Δ := [le one d, le d u, bounded q one (succ u)]
  have use : Uses (theory M x) Δ := by simp [Uses,Δ,hd,hu,e]
  exact close (maximal M x) use (bounded_radius_mono_den Prf.hyp0
    (le_trans Prf.hyp1 (le_succ_self _)) Prf.hyp2)

theorem select_relation {P m R : PTm 1} {z : PTm 1 → PTm 1}
    (h : Obstruction (theory M x) P m R z) :
    ∃ f : PTm 1 → PTm 1, (∀ u, le u (f u) ∈ theory M x) ∧
      Root (theory M x) P m R (z ∘ f) ∧ ¬ Minimal (theory M x) m (z ∘ f) := by
  obtain ⟨A,ha,a⟩ := h
  have b (u : PTm 1) := a (succ u)
    (close (maximal M x) (Γ := []) (by simp [Uses]) (Common.one_le_succ u)) u
  let f := fun u => Classical.choose (b u)
  have e (u : PTm 1) : le u (f u) ∈ theory M x ∧
      common (theory M x) P m A R (succ u) (z (f u)) := Classical.choose_spec (b u)
  refine ⟨f,fun u => (e u).1,?_,?_⟩
  · intro d hd
    exact ⟨d,fun u hu => ⟨(e u).2.1,loosen hd hu (e u).2.2.1⟩⟩
  · intro minimal
    apply minimal A ha
    exact fun d hd => ⟨d,fun u hu => loosen hd hu (e u).2.2.2⟩

theorem domain_iff_all_roots (g : Generated M x) (P m : PTm 1) (hm : le one m ∈ theory M x) :
    domain (rows (normalized P m) m) m ∈ theory M x ↔
      ∀ z, Root (theory M x) P m (radius P m) z → Minimal (theory M x) m z := by
  constructor
  · exact fun hd _ root => minimal_of_separated ((domain_iff_separated g hm root).mp hd)
  · intro h
    by_contra hd
    obtain ⟨f,_,root,ne⟩ := select_relation ((first_obstruction g P m hm).mpr hd)
    exact ne (h _ root)

#print axioms select_relation
#print axioms domain_iff_all_roots

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
