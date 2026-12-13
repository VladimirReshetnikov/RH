import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldSelection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldEmbedding

/-! One fixed label suffices for the qualitative field criterion. Quantifying over finer precision choices accounts for the possible absence of a coherent ordering of the raw root lists. -/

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
open TerminalTraceGram (Data)
open TerminalLatticeSample (fieldInput)
open RationalSupMetric (denominatorOf)
open TerminalLatticeSource (radius)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalQuotientDomain (domain)

variable {M : PRAModel} {x : M.V}

def FirstLabel (Ω : Set (Fm PTm 1)) (P m : PTm 1) :=
  ∀ f : PTm 1 → PTm 1, (∀ u, le u (f u) ∈ Ω) →
    Minimal Ω m (sample P m (fun _ => zero) ∘ f)

theorem domain_iff_first_label (g : Generated M x) (P m : PTm 1) (hm : le one m ∈ theory M x) :
    domain (rows (normalized P m) m) m ∈ theory M x ↔ FirstLabel (theory M x) P m := by
  constructor
  · intro hd f hf
    apply (domain_iff_all_roots g P m hm).mp hd
    intro d h
    refine ⟨d,?_⟩
    intro u hu
    have fine : le d (f u) ∈ theory M x :=
      close (maximal M x) (Γ := [le d u,le u (f u)]) (by simp [Uses,hu,hf u])
        (le_trans Prf.hyp0 Prf.hyp1)
    exact root_at P m (f u) zero d hm h fine
  · intro h
    by_contra hd
    obtain ⟨f,hf,_,ne⟩ := select_relation ((first_obstruction g P m hm).mpr hd)
    exact ne (h f hf)

theorem field_iff_first_label (g : Generated M x) (a : Data 1) (L r : PTm 1) :
    fieldInput a L r ∈ theory M x ↔
      le one a.degree ∈ theory M x ∧
      (∀ i : PTm 1, lt i a.degree ∈ theory M x →
        (denominatorOf (entry a.generator i) ≐ one) ∈ theory M x) ∧
      (embed (entry a.generator (pred a.degree)) ≐ qzero) ∉ theory M x ∧
      FirstLabel (theory M x) a.generator a.degree := by
  rw [field_iff_trials g]
  apply and_congr_right
  intro hm
  exact and_congr Iff.rfl (and_congr Iff.rfl
    ((domain_iff_trials g a.generator a.degree hm).symm.trans
      (domain_iff_first_label g a.generator a.degree hm)))

#print axioms domain_iff_first_label
#print axioms field_iff_first_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
