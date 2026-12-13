import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceMultiplication

/-! Identify the left factor read by a network digit with the value of
the labelled column block, using only layout and retained validity. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (qField nField mField sField vField subst_qField subst_nField subst_mField
  subst_sField subst_vField)
open MinorSite (count subst_count)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open MinorAxis (eField setup setup_at subst_setup actions actions_at subst_actions fits_of_prefix)
open MinorSite (prefixDiagram prefixActions prefix_count prefix_left valid_at diagram localLeft)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open MinorSubst (wordCount left_word_value power_specialization left_word_labels)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem digit_bound (T D Q s i : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    let t := entry T s
    Γ ⊢[PRAAx] lt i (wordCount (mField t) (vField t) (count D s)) := by
  let t := entry T s
  have e := (setup_at T D Q s h hs).andE₂
  refine lt_congr (.eqRefl _) ?_ hi
  refine Prf.eqTrans ?_ (prefix_count (eField t) (mField t) (sField t) (vField t) (count D s))
  change _ ⊢[PRAAx] retainedFillingCount (diagram D s) (count D s) ≐ _
  ipra_congr (retainedFillingCount (var 0) (var 1) : PTm 2)
    with [e,.eqRefl (count D s)] using [subst_retainedFillingCount]

theorem local_weight (T D Q b z s i : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (hs : Γ ⊢[PRAAx] lt s Q)
    (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    let t := entry T s
    Γ ⊢[PRAAx] localLeft (actions (sample T Q b z) D Q) D s i ≐
      MinorSubst.leftValue (source t b z) (mField t) (sField t) (vField t) (count D s) i := by
  let t := entry T s
  have a := (actions_at (sample T Q b z) D Q s hs).eqTrans (action_sample T Q b z s _ hs)
  have e := (setup_at T D Q s h hs).andE₂
  unfold localLeft
  refine Prf.eqTrans ?_ (prefix_left _ (eField t) _ _ _ _ _ (digit_bound T D Q s i h hs hi))
  ipra_congr (MinorSite.weight (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [a,e,.eqRefl (count D s),.eqRefl i] using [MinorSite.subst_weight]

theorem local_block (T D Q B w b z s : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (fit : Γ ⊢[PRAAx] retainedFits Q B D w) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] localLeft (actions (sample T Q b z) D Q) D s (digit B w s) ≐
      atBlock T D B w b z s := by
  have hi := retained_digit _ _ _ _ _ fit hs
  have k := digit_bound T D Q s _ h hs hi
  have a := setup_at T D Q s h hs
  have f := fits_of_prefix _ _ _ _ _ _ a.andE₂ (MinorSite.valid_at _ _ _ ok hs)
  refine (local_weight T D Q b z s _ h hs hi).eqTrans ?_
  refine (left_word_value _ _ _ _ _ _ _ _ a.andE₁ f k).eqTrans ?_
  exact (power_specialization _ _ _ _ _ (left_word_labels _ _ _ _ _ _ _ a.andE₁ f k)).eqTrans
    (TerminalFillingPolynomialProduct.filling_polynomial_value _ _ _ _)

#print axioms digit_bound
#print axioms local_weight
#print axioms local_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
