import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientMass
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPacketSources

/-! # Original observations indexed by last row and group element

A translated response can retain the actual endpoint, including
any transport needed for that endpoint. All selected columns use
the same support list with its own height bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell table table_lookup)
open TerminalGeneratorProjection (source)
open TerminalGeneratorReference (sources)

def translatedSources (M : PRAModel) (z : M.V) (A R m D H u d k G X r : PTm 1) :=
  ∀ h, lt h u ∈ theory M z → ∀ j, lt j k ∈ theory M z →
    ∀ l, lt l d ∈ theory M z → ∀ t, lt t G ∈ theory M z →
      let V := entry (cell R h j) t
      (lt j r ∈ theory M z → ∀ a, lt a X ∈ theory M z → source A m D H (cell V a l) ∈ theory M z) ∧
      (le r j ∈ theory M z → source A m D H (entry V l) ∈ theory M z)

theorem shared_sources {M : PRAModel} {z : M.V} (gen : Generated M z) {c : PTm 2}
    {A R S m D H B u d k G X r w : PTm 1}
    (coef : columnSources A m D H (column c m G w) G ∈ theory M z)
    (weights : columnSources A m D B S X ∈ theory M z)
    (size : le B H ∈ theory M z) (hr : le r k ∈ theory M z)
    (inputs : translatedSources M z A R m D H u d k G X r) :
    sources A (packets c R (table (var 2) u k S) m G w u k r) m D H u d k G X r ∈ theory M z := by
  refine packet_sources gen coef ?_ ?_ hr
  · intro h hh j sel hj
    refine ⟨?_,fun l hl t ht => (inputs h hh j hj l hl t ht).1 sel⟩
    ipra_derive [hh,hj,weights,size]
    have e := table_lookup (var 2) _ _ S h j hh hj
    ipra_rw [e] using [subst_columnSources]
    exact raise_height weights size
  · exact fun h hh j hj aux l hl t ht => (inputs h hh j hj l hl t ht).2 aux

#print axioms shared_sources

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
