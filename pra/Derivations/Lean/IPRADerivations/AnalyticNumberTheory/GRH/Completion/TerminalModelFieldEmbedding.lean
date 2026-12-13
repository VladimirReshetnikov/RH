import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelFieldObserved

/-! Existence of a bounded Cauchy root with no shorter rational relation is equivalent to the field test once the elementary coefficient conditions hold. Every observed label gives such a root in the forward direction. -/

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
open TerminalLatticeSample (source_of_field)
open TerminalLatticeSource (radius)
open TerminalCrossScalar (rows)
open TerminalLatticeCyclic (normalized)
open TerminalQuotientDomain (domain)

variable {M : PRAModel} {x : M.V}

def PrimitiveRoot (Ω : Set (Fm PTm 1)) (P m R : PTm 1) (z : PTm 1 → PTm 1) :=
  Root Ω P m R z ∧ Cauchy Ω z ∧ Minimal Ω m z

theorem branch_of_field (g : Generated M x) (a : Data 1) (L r i : PTm 1)
    (h : fieldInput a L r ∈ theory M x) (hi : lt i a.degree ∈ theory M x) :
    PrimitiveRoot (theory M x) a.generator a.degree (radius a.generator a.degree)
      (branch a.generator a.degree i) := by
  have hm : le one a.degree ∈ theory M x := h.1
  have hd : domain (rows (normalized a.generator a.degree) a.degree) a.degree ∈ theory M x :=
    h.2.2.1
  have rank : TerminalEulerRank.test a.generator a.degree ∈ theory M x :=
    close (maximal M x) (Γ := [fieldInput a L r]) (by simp [Uses,h])
      (source_of_field a L r Prf.hyp0).andE₂.andE₂
  have root := branch_root hi rank
  have c := branch_cauchy hi rank
  exact ⟨root,c,(domain_iff_minimal g hm root c).mp hd⟩

theorem field_iff_root (g : Generated M x) (a : Data 1) (L r : PTm 1) :
    fieldInput a L r ∈ theory M x ↔
      le one a.degree ∈ theory M x ∧
      (∀ i : PTm 1, lt i a.degree ∈ theory M x →
        (denominatorOf (entry a.generator i) ≐ one) ∈ theory M x) ∧
      (embed (entry a.generator (pred a.degree)) ≐ qzero) ∉ theory M x ∧
      ∃ R z, PrimitiveRoot (theory M x) a.generator a.degree R z := by
  constructor
  · intro h
    obtain ⟨hm,int,c,_⟩ := (field_iff_trials g a L r).mp h
    exact ⟨hm,int,c,_,_,branch_of_field g a L r zero h hm⟩
  · rintro ⟨hm,int,c,R,z,root,cauchy,minimal⟩
    exact field_of_minimal g a L r hm int c root cauchy minimal

#print axioms branch_of_field
#print axioms field_iff_root

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances.Field
