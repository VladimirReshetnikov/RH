import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetSlots

/-! At one position of a determinant word the frame price is
indexed by the ordinal and the filling charge by the selected label. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalFillingKronecker (labelRange weightedLabels weightOfLabel weighted_labels_body_at)
open TerminalJetChain (charge labelWeight label_at)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord selected_label_at)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums (reader reader_at read)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grade_cell (Q N R W I L s V u k : PTm n) (hr : Γ ⊢[PRAAx] slotRecord Q N s V)
    (hu : Γ ⊢[PRAAx] lt u (sndT V)) (hk : Γ ⊢[PRAAx] lt k (sndT V)) :
    Γ ⊢[PRAAx] entry (grades Q N R W I L) (cell (slotMatrix N s V) u k) ≐
      price R W I L s (sndT V) k (entry (fstT V) u) := by
  have hb : Γ ⊢[PRAAx] lt (entry (fstT V) u) N := by
    ipra_elim hr.andE₂.andE₂ at u with [hu] using [labelRange,subst_entry]
  exact (entry_congr (.eqRefl _) (slot_cell _ _ _ _ _ hu hk)).eqTrans
    (grade_slot _ _ _ _ _ _ _ _ _ _ hr.andE₁ hr.andE₂.andE₁ hk hb)

theorem selected (Q N R W I L s V w k : PTm n) (hr : Γ ⊢[PRAAx] slotRecord Q N s V)
    (hk : Γ ⊢[PRAAx] lt k (sndT V)) :
    let h := sndT V
    let labels := selectedLabelWord (slotMatrix N s V) h w h
    let x := LeanProofs.IPRA.Foundations.RuntimePermutationSums.data h w (pairT (entry W s) V)
    Γ ⊢[PRAAx] inst2 (weightOfLabel labelWeight) k (pairT labels (grades Q N R W I L)) ≐
      I * inst2 weightBody k (cell R s h) + L * inst2 (reader MinorSubst.weightBody) k x := by
  intro h labels x
  refine (weighted_labels_body_at _ _ _ _).eqTrans ?_
  rw [label_at,weight_at]
  refine (entry_congr (.eqRefl _) (selected_label_at _ _ _ _ _ hk)).eqTrans ?_
  refine (grade_cell _ _ _ _ _ _ _ _ _ _ hr (digit_bound _ _ _ hk) hk).eqTrans ?_
  exact congrAdd (.eqRefl _) (congrMul (.eqRefl _)
    ((reader_at MinorSubst.weightBody h w (pairT (entry W s) V) k).eqTrans
      (MinorSubst.weight_at _ _ _)).eqSymm)

#print axioms grade_cell
#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
