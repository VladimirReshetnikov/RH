import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetBox

/-! Each retained permutation pays exactly the same column cost.
Reindexing is needed only for the label-dependent part. -/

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
open LeanProofs.IPRA.Foundations.RuntimePermutationWords
  (permutationBit retained_bound retained_valid checker_reflection)
open LeanProofs.IPRA.Foundations.RuntimePermutationSums (permutation_sum)
open GaussianPolynomialDeterminant (wordCode)
open MinorBudget (boxCharge subst_boxCharge)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_prices (f g b : PTm 2) (N I L x y z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ inst2 f (var 0) (Syn.shift x) ≐
      Syn.shift I * inst2 g (var 0) (Syn.shift y) + Syn.shift L * inst2 b (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ I * ap2 (sumF g) N y + L * ap2 (sumF b) N z := by
  ipra_sum_lin on N [hi]
  exact h.allOpen.wk.impE hi

def columnPrice (R W I L s V : PTm n) :=
  I * weight (cell R s (sndT V)) (sndT V) + L * boxCharge (entry W s) V
ipra_subst columnPrice

theorem word_price (Q N R W I L s V w : PTm n)
    (hr : Γ ⊢[PRAAx] slotRecord Q N s V)
    (hw : Γ ⊢[PRAAx] lt w (LeanProofs.IPRA.Foundations.RuntimePermutationWords.horizon (sndT V)))
    (hp : Γ ⊢[PRAAx] permutationBit (sndT V) w ≐ one) :
    Γ ⊢[PRAAx] weightedLabels labelWeight
      (selectedLabelWord (slotMatrix N s V) (sndT V) w (sndT V))
      (grades Q N R W I L) (sndT V) ≐ columnPrice R W I L s V := by
  have h := permutation_sum MinorSubst.weightBody (sndT V) w (pairT (entry W s) V) hw hp
  unfold weightedLabels columnPrice weight boxCharge
  unfold LeanProofs.IPRA.Foundations.RuntimePermutationSums.ordinary
    LeanProofs.IPRA.Foundations.RuntimePermutationSums.total at h
  refine Prf.eqTrans ?_ (congrAdd (.eqRefl _) (congrMul (.eqRefl _) h))
  refine sum_prices _ weightBody _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hr] using [subst_slotRecord,subst_selectedLabelWord,subst_slotMatrix,
    subst_grades,subst_cell,subst_entry,LeanProofs.IPRA.Foundations.RuntimePermutationSums.subst_data]
  exact selected _ _ _ _ _ _ _ _ _ _ hr hi

theorem retained_price (Q N R W I L s V t : PTm n)
    (hr : Γ ⊢[PRAAx] slotRecord Q N s V)
    (ht : Γ ⊢[PRAAx] lt t (LeanProofs.IPRA.Foundations.RuntimePermutationWords.count (sndT V))) :
    Γ ⊢[PRAAx] weightedLabels labelWeight
      (selectedLabelWord (slotMatrix N s V) (sndT V) (wordCode (sndT V) t) (sndT V))
      (grades Q N R W I L) (sndT V) ≐ columnPrice R W I L s V :=
  word_price _ _ _ _ _ _ _ _ _ hr (retained_bound _ _ ht)
    ((checker_reflection _ _).iffMpr (retained_valid _ _ ht))

#print axioms sum_prices
#print axioms word_price
#print axioms retained_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
