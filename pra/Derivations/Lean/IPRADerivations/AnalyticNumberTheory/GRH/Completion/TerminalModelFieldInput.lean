import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalModelDomain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCommon

/-! Assemble the field tests from integer coefficients, a nonzero constant, and nonvanishing of products. Read a usable coefficient index from a single nonzero evaluation of a multiplier. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open TerminalModelNumerals (Generated)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalMonicSplitProduct (productRemainder)
open RationalGaussianEmbedding (embed embed_congr embed_recode)
open RationalSupMetric (denominatorOf)
open GaussianRationalHorner (qzero evaluate)
open RationalMonicScalarRemainderSpecialization (scalarRows)
open TerminalTraceGram (Data)
open TerminalLatticeSource (integers singleton)
open TerminalLatticeCyclic (normalized normalized_at)
open TerminalCrossScalar (rows)
open TerminalLatticeSample (fieldInput fixed polynomial liveEntries witness value_detects)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

theorem field_of_coefficients (g : Generated M x) (a : Data 1) (L r : PTm 1)
    (degree : le one a.degree ∈ theory M x)
    (integral : ∀ i : PTm 1, lt i a.degree ∈ theory M x →
      (denominatorOf (entry a.generator i) ≐ one) ∈ theory M x)
    (constant : (embed (entry a.generator (pred a.degree)) ≐ qzero) ∉ theory M x)
    (test : let m := a.degree
      let F := (fixed a L r).F
      ∀ G H : PTm 1, rowShape G m zero ∈ theory M x → rowShape H m zero ∈ theory M x →
        occurs G m (theory M x) → occurs H m (theory M x) →
        occurs (productRemainder F G H m) m (theory M x)) :
    fieldInput a L r ∈ theory M x := by
  have int : integers a.generator a.degree ∈ theory M x := by
    rw [integers,all_iff g]
    intro i
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,denominatorOf,PTm.subst_succ,subst_sndT,subst_entry,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero,one,PTm.subst_zero]
    exact integral i
  exact ⟨degree,int,domain_of_coefficients g _ _ test,constant⟩

def value (P m z : PTm 1) := evaluate (scalarRows (rows (normalized P m) m) m) z

theorem index_of_value (g : Generated M x) (P m z : PTm 1)
    (a : (value P m z ≐ qzero) ∉ theory M x) : ∃ i, witness P m i ∈ theory M x := by
  have ne : neg (value P m z ≐ qzero) ∈ theory M x := a
  have nz := of_derivation (ipra_uses [ne])
    (value_detects (rows (normalized P m) m) m z Prf.hyp0)
  obtain ⟨i,hi,bad⟩ := (occurs_iff g (rows (normalized P m) m) m).mpr nz
  refine ⟨i,hi,?_⟩
  intro h
  apply bad
  have eq : (embed (entry P i) ≐ qzero) ∈ theory M x := h
  refine of_derivation (ipra_uses [hi, eq]) ?_
  exact (embed_congr ((singleton (normalized P m) m i Prf.hyp0).eqTrans
    (normalized_at P m i Prf.hyp0))).eqTrans ((embed_recode _).eqTrans Prf.hyp1)

theorem live_of_values (g : Generated M x) (a : Data 1) (L r : PTm 1)
    (volume : ∃ z, (value (polynomial L a.volume) a.degree z ≐ qzero) ∉ theory M x)
    (gamma : (monus a.columns r ≐ zero) ∈ theory M x ∨
      ∃ z, (value (polynomial L a.gamma) a.degree z ≐ qzero) ∉ theory M x) :
    ∃ j k, liveEntries a L r j k ∈ theory M x := by
  obtain ⟨z,v⟩ := volume
  obtain ⟨k,vk⟩ := index_of_value g _ _ _ v
  rcases gamma with done | ⟨w,h⟩
  · exact ⟨zero,k,.inl done,vk⟩
  · obtain ⟨j,hj⟩ := index_of_value g _ _ _ h
    exact ⟨j,k,.inr hj,vk⟩

#print axioms field_of_coefficients
#print axioms index_of_value
#print axioms live_of_values

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalModelInstances
