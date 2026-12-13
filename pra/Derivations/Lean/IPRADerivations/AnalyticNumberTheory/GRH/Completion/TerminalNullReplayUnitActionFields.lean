import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceConstruction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationLocal

/-! Read the label matrix, repeated site and target word of a computed
record. Its setup and the local diagram certify the two matrix dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open MinorSubst (powerSites subst_powerSites)
open MinorAxis (setup setup_at mField qField nField sField vField eField subst_sField subst_vField
  subst_eField subst_mField subst_qField subst_nField)
open MinorSource (records record_at record_address repeatSite active)
open MinorSite (count radix diagram siteValues subst_siteValues)
open MinorSubst (minorProd subst_minorProd fitsSource subst_fitsSource)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem record_fields (D E V G C m Q b s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    let t := entry (records D E V G C m Q b) s
    Γ ⊢[PRAAx] eField t ≐ entry E s ⋏ sField t ≐ repeatSite s (count D s) ⋏ vField t ≐ entry V s := by
  dsimp only
  ipra_rw [record_at D E V G C m Q b s hs] using [subst_eField,subst_sField,subst_vField]
  have h := (MinorAxis.fields_at (Γ := Γ) zero (entry E s) G C m Q b
    (repeatSite s (count D s)) (entry V s)).andE₂
  exact .andI h.andE₁ h.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂

theorem record_context (D E V G C m Q b s : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (hs : Γ ⊢[PRAAx] lt s Q) :
    let t := entry (records D E V G C m Q b) s
    Γ ⊢[PRAAx] slotLayout Q b (sField t) (vField t) (count D s) ⋏
      fitsSource m (vField t) (count D s) := by
  intro t
  have a := record_address D E V G C m Q b s hs
  have lay := setup_at _ _ _ _ shape hs
  have fit := MinorAxis.fits_of_prefix _ _ _ _ _ _ lay.andE₂ (MinorSite.valid_at _ _ _ ok hs)
  have slots := lay.andE₁
  ipra_rw [a.andE₂.andE₁,a.andE₂.andE₂.andE₁] at slots using [subst_slotLayout]
  ipra_rw [a.andE₁] at fit using [subst_fitsSource]
  exact .andI slots fit

#print axioms record_fields
#print axioms record_context

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
