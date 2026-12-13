import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceRecords
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceAddressedImage

/-! The computed records enforce the common address layout, leaving only
the source diagram and slot validity conditions for the sample identity. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (mField qField nField gField cField sField subst_mField subst_qField subst_nField
  subst_gField subst_cField subst_sField)
open MinorSite (count subst_count)
open MinorAxis (fields_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem record_address (D E V G C m Q N s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] addressedAt (records D E V G C m Q N) D Q G C m N s := by
  have a := (fields_at (Γ := Γ) zero (entry E s) G C m Q N (repeatSite s (count D s))
    (entry V s)).andE₂.andE₂
  have b := a.andE₂.andE₂
  have c := b.andE₂.andE₂
  simp only [addressedAt]
  ipra_rw [record_at D E V G C m Q N s hs] using [subst_mField,subst_qField,subst_nField,
    subst_gField,subst_cField,subst_sField,subst_belongs]
  refine .andI b.andE₁ (.andI b.andE₂.andE₁ (.andI c.andE₁
    (.andI a.andE₁ (.andI a.andE₂.andE₁ ?_))))
  unfold record
  ipra_rw [c.andE₂.andE₁] using [subst_belongs]
  exact repeat_belongs _ _

theorem records_addressed (D E V G C m Q N : PTm n) :
    Γ ⊢[PRAAx] addressed (records D E V G C m Q N) D Q G C m N := by
  unfold addressed
  ipra_enter [hs] using [subst_records]
  exact record_address _ _ _ _ _ _ _ _ _ hs

theorem records_samples (D E V Z G C m Q N H : PTm n)
    (a : Γ ⊢[PRAAx] MinorAxis.setup (records D E V G C m Q N) D Q) :
    let T := records D E V G C m Q N
    Γ ⊢[PRAAx] matchesGrid T D Z Q (succ (degree T D Q))
      (image T D Q (table T D Z Q) G C m N) H :=
  addressed_samples _ _ _ _ _ _ _ _ H a (records_addressed _ _ _ _ _ _ _ _)

#print axioms record_address
#print axioms records_addressed
#print axioms records_samples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
