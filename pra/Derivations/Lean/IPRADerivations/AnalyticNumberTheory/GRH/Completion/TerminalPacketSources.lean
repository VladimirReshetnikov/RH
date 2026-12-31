import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCoefficientTable
import IPRADerivations.Foundations.GeneratedModels.EnterTactic

/-! # Source checks for packets with a common coefficient column

Check the group column once. Each selected packet then needs its
support weights and response matrices. The direct packets use
only a matrix of observations. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory mem_and_iff mem_imp_iff)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open TerminalGeneratorCoordinate (selectedRows directRows subst_selectedRows subst_directRows)
open TerminalGeneratorProjection (source subst_source)
open TerminalGeneratorReference (sources classSources coordinateSources live subst_classSources
  subst_coordinateSources subst_live)
open TerminalGeneratorTranslate (entries subst_entries)
open TerminalThetaPolynomial (response support subst_response subst_support group subst_group)

variable {M : PRAModel} {z : M.V} {c : PTm 2} {A m D H N w X : PTm 1}

theorem selected_sources (gen : Generated M z) (R S l : PTm 1)
    (coeff : columnSources A m D H (column c m N w) N ∈ theory M z)
    (weights : columnSources A m D H S X ∈ theory M z)
    (inputs : ∀ t, lt t N ∈ theory M z → ∀ a, lt a X ∈ theory M z →
      source A m D H (cell (entry R t) a l) ∈ theory M z) :
    selectedRows A (packet c R S m N w) m D H l N X ∈ theory M z := by
  unfold selectedRows
  ipra_model_enter gen [t,ht] using [Fm.subst_and,subst_entries,subst_source,subst_cell,subst_group,
    PTm.subst_zero,mem_and_iff]
  constructor
  · unfold entries
    ipra_model_enter gen [a,ha] using [Fm.subst_and,subst_source,subst_cell,subst_response,
      subst_support,PTm.subst_zero]
    ipra_derive [v := inputs t ht a ha,weights,ha]
    unfold response support packet
    ipra_rw [fst_pair R (pairT S (column c m N w)),(snd_pair R (pairT S (column c m N w))).fstE]
      using [subst_source,subst_cell,subst_entry]
    exact .andI v (source_at weights ha)
  · ipra_derive [ht,coeff]
    unfold group packet
    ipra_rw [(snd_pair R (pairT S (column c m N w))).sndE] using [subst_source,subst_cell]
    exact source_at coeff ht

theorem direct_sources (gen : Generated M z) (R l : PTm 1)
    (coeff : columnSources A m D H (column c m N w) N ∈ theory M z)
    (inputs : ∀ t, lt t N ∈ theory M z → source A m D H (cell R t l) ∈ theory M z) :
    directRows A (pairT R (column c m N w)) m D H l N ∈ theory M z := by
  unfold directRows
  ipra_model_enter gen [t,ht] using [Fm.subst_and,subst_source,subst_cell,subst_fstT,
    subst_sndT,PTm.subst_zero]
  ipra_derive [v := inputs t ht,ht,coeff]
  ipra_rw [fst_pair,snd_pair] using [subst_source,subst_cell]
  exact .andI v (source_at coeff ht)

theorem packet_sources (gen : Generated M z) {R S u d k r : PTm 1}
    (coeff : columnSources A m D H (column c m N w) N ∈ theory M z)
    (selected : ∀ h, lt h u ∈ theory M z → ∀ j, lt j r ∈ theory M z → lt j k ∈ theory M z →
      columnSources A m D H (cell S h j) X ∈ theory M z ∧
      ∀ l, lt l d ∈ theory M z → ∀ t, lt t N ∈ theory M z → ∀ a, lt a X ∈ theory M z →
        source A m D H (cell (entry (cell R h j) t) a l) ∈ theory M z)
    (direct : ∀ h, lt h u ∈ theory M z → ∀ j, lt j k ∈ theory M z → le r j ∈ theory M z →
      ∀ l, lt l d ∈ theory M z → ∀ t, lt t N ∈ theory M z →
        source A m D H (cell (cell R h j) t l) ∈ theory M z)
    (hr : le r k ∈ theory M z) :
    sources A (packets c R S m N w u k r) m D H u d k N X r ∈ theory M z := by
  unfold sources
  ipra_model_enter gen [h,hh] using [subst_classSources]
  unfold classSources
  ipra_model_enter gen [l,hl] using [subst_coordinateSources]
  unfold coordinateSources
  ipra_model_enter gen [j,hj] using [subst_live,subst_cell]
  rw [live,mem_and_iff,mem_imp_iff,mem_imp_iff]
  constructor
  · intro sel
    obtain ⟨b,v⟩ := selected h hh j sel hj
    ipra_derive [p := selected_sources gen _ _ l coeff b (v l hl),hh,hr,sel]
    ipra_rw [selected_packet c R S m N w hh hr sel] using [subst_selectedRows]
    exact p
  · intro aux
    ipra_derive [p := direct_sources gen _ l coeff (direct h hh j hj aux l hl),hh,hj,aux]
    ipra_rw [direct_packet c R S m N w hh hj aux] using [subst_directRows]
    exact p

#print axioms selected_sources
#print axioms direct_sources
#print axioms packet_sources

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
