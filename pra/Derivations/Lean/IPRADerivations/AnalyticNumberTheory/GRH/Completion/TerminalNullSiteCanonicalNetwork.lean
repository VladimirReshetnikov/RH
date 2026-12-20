import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalSetup

/-! Instantiate the family data of a network from its selector lists. The same bounds supply network validity, labels and layout. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.MaximalContexts (item)
open TerminalSourceFamilyTable (horizon subst_horizon)
open MinorSource (records)
open MinorAxis (setup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def fullNetwork (a : FamilyNetwork n) (V b : PTm n) : FamilyNetwork n :=
  { a with records := fullRecords V a.m a.Q b }

theorem full_horizon (V m Q b s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] horizon (tupleFamily (fullRecords V m Q b) s).shape ≐ b := by
  ipra_rw [(full_record_fields V m Q b s hs).andE₂.andE₂.andE₁] using [subst_horizon]
  exact (full_extent (entry V s) m b).andE₁

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1) (V b : PTm 1)

theorem full_valid (ok : tableBounds V a.m a.Q b ∈ theory M x) (hb : le b a.N ∈ theory M x) :
    (fullNetwork a V b).valid (theory M x) := by
  intro s hs
  have use := ipra_uses [ok, hb, hs]
  have f := (full_labelled V a.m a.Q b s (item use 0) (item use 2)).andE₂
  have h := full_horizon V a.m a.Q b s (item use 2)
  exact ⟨of_derivation use f.andE₁, of_derivation use f.andE₂,
    of_derivation use (le_congr h.eqSymm (.eqRefl _) Prf.hyp1)⟩

theorem full_network (G C : PTm 1) (ok : tableBounds V a.m a.Q b ∈ theory M x)
    (hb : le b a.N ∈ theory M x) :
    let A := fullNetwork a V b
    let T := records A.records (fullLabels A.m A.Q) V G C A.m A.Q b
    A.valid (theory M x) ∧ labels A.records A.m A.Q ∈ theory M x ∧ setup T A.records A.Q ∈ theory M x := by
  intro A T
  have use := ipra_uses [ok]
  exact ⟨full_valid a V b ok hb, of_derivation use (full_labels _ _ _ _ Prf.hyp0),
    of_derivation use (full_setup _ _ _ _ G C Prf.hyp0)⟩

#print axioms full_horizon
#print axioms full_valid
#print axioms full_network

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
