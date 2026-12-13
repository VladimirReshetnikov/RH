import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayResidualPad

/-! Every word of a genuine slot matrix reads only unchanged entries, since each digit lies below the column height. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorSubst (slotHeight slotOrdinal subst_slotHeight subst_slotOrdinal slot_indices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell)
open TerminalFillingKronecker (labelRange weightedLabels subst_weightedLabels weighted_labels_body_at)
open TerminalJetChain (labelWeight label_at)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord selected_label_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit_bound)

theorem padded_cell (Q b L C s V u k : PTm n) (hr : Γ ⊢[PRAAx] slotRecord Q b s V)
    (hu : Γ ⊢[PRAAx] lt u (sndT V)) (hk : Γ ⊢[PRAAx] lt k (sndT V)) :
    Γ ⊢[PRAAx] entry (padded Q b L C) (cell (slotMatrix b s V) u k) ≐
      entry C (cell (slotMatrix b s V) u k) := by
  have h : Γ ⊢[PRAAx] lt (entry (fstT V) u) b := by
    ipra_elim hr.andE₂.andE₂ at u with [hu] using [labelRange,subst_entry]
  have e := slot_cell b s V u k hu hk
  exact (entry_congr (.eqRefl _) e).eqTrans
    ((padded_slot _ _ _ _ _ _ _ _ hr.andE₁ hr.andE₂.andE₁ hk h).eqTrans
      (entry_congr (.eqRefl _) e).eqSymm)

theorem padded_word (Q b L C s V w : PTm n) (hr : Γ ⊢[PRAAx] slotRecord Q b s V) :
    let h := sndT V
    let labels := selectedLabelWord (slotMatrix b s V) h w h
    Γ ⊢[PRAAx] weightedLabels labelWeight labels (padded Q b L C) h ≐
      weightedLabels labelWeight labels C h := by
  dsimp only [weightedLabels]
  apply sum_congr_bounded
  ipra_enter [hk] with [hr] using [subst_slotRecord,subst_selectedLabelWord,subst_slotMatrix,subst_padded]
  refine (weighted_labels_body_at _ _ _ _).eqTrans
    (Prf.eqTrans ?_ (weighted_labels_body_at _ _ _ _).eqSymm)
  rw [label_at,label_at]
  ipra_scope k sh Δ shifting [b,s,V,w]
  let h := sndT V'
  have e := selected_label_at (slotMatrix b' s' V') h w' h k hk
  exact (entry_congr (.eqRefl _) e).eqTrans
    ((padded_cell _ _ _ _ _ _ _ _ hr (digit_bound _ _ _ hk) hk).eqTrans
      (entry_congr (.eqRefl _) e).eqSymm)

theorem padded_column (Q b L C S V r j w : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q b S V r) (hj : Γ ⊢[PRAAx] lt j r) :
    let c := entry (slotFilling b S V r) j
    let labels := selectedLabelWord (fstT c) (sndT c) w (sndT c)
    Γ ⊢[PRAAx] weightedLabels labelWeight labels (padded Q b L C) (sndT c) ≐
      weightedLabels labelWeight labels C (sndT c) := by
  intro c
  have hr : Γ ⊢[PRAAx] slotRecord Q b (entry S j) (entry V j) := by
    ipra_elim layout at j with [hj] using [slotLayout,subst_slotRecord,subst_entry]
  have h : Γ ⊢[PRAAx] sndT c ≐ sndT (entry V j) := slot_height _ _ _ _ _ hj
  have f : Γ ⊢[PRAAx] fstT c ≐ slotMatrix b (entry S j) (entry V j) :=
    (slot_column _ _ _ _ _ hj).fstE
  dsimp only
  ipra_rw [f,h] using [subst_weightedLabels,subst_selectedLabelWord]
  exact padded_word _ _ _ _ _ _ _ hr

#print axioms padded_cell
#print axioms padded_word
#print axioms padded_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplayLinear
