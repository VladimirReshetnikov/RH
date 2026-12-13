import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceTransport

/-! A common direction substitution shares the right scalar table,
weights and matrix dimensions across the blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (xField eField gField cField nField qField mField sField vField subst_xField
  subst_eField subst_gField subst_cField subst_nField subst_qField subst_mField subst_sField subst_vField)
open MinorSite (radix subst_radix count subst_count siteValues subst_siteValues)
open MinorSubst (assignment subst_assignment powerSites subst_powerSites fillingValue subst_fillingValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sharedAt (t a y Y G C m Q N : PTm n) :=
  mField t ≐ m ⋏ qField t ≐ Q ⋏ nField t ≐ N ⋏
    gField t ≐ G ⋏ cField t ≐ C ⋏ siteValues (eField t) a (mField t) (qField t) y ≐ Y
ipra_subst sharedAt

def global (b z Y G C m Q N : PTm n) :=
  assignment (powerSites b z Q N m) Y G C m Q N
ipra_subst global

def atSource (t a y b z r : PTm n) :=
  fillingValue (assignment (source t b z) (siteValues (eField t) a (mField t) (qField t) y)
    (gField t) (cField t) (mField t) (qField t) (nField t))
      (slotFilling (nField t) (sField t) (vField t) r) r

theorem common_direction (t u a y Y G C m Q N b z r : PTm n)
    (hx : Γ ⊢[PRAAx] xField u ≐ source t b z)
    (ht : Γ ⊢[PRAAx] sndT u ≐ sndT t) (h : Γ ⊢[PRAAx] sharedAt t a y Y G C m Q N) :
    Γ ⊢[PRAAx] MinorAxis.direction u a y r ≐
      fillingValue (global b z Y G C m Q N) (slotFilling N (sField t) (vField t) r) r := by
  refine Prf.eqTrans (show Γ ⊢[PRAAx] MinorAxis.direction u a y r ≐ atSource t a y b z r from ?_) ?_
  · simp only [MinorAxis.direction,atSource]
    ipra_rw [hx] using [subst_assignment,subst_fillingValue]
    unfold eField gField cField mField qField nField sField vField
    ipra_rw [ht] using [subst_siteValues,subst_assignment,subst_fillingValue,subst_slotFilling]
  have e := h.andE₂.andE₂.andE₂
  have tail := e.andE₂
  unfold atSource source global
  ipra_rw [tail.andE₂,h.andE₁,h.andE₂.andE₁,h.andE₂.andE₂.andE₁,e.andE₁,tail.andE₁]
    using [subst_assignment,subst_powerSites,subst_fillingValue,subst_slotFilling,subst_siteValues]

#print axioms common_direction

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
