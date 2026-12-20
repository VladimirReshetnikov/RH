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
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open MinorAxis (nField mField sField vField)
open MinorSite (count)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit)
open MinorAxis (eField setup setup_at actions actions_at fits_of_prefix)
open MinorSite (prefix_left valid_at localLeft)
open MinorSubst (wordCount)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem digit_bound (T D Q s i : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    let t := entry T s
    Γ ⊢[PRAAx] lt i (wordCount (mField t) (vField t) (count D s)) := by
  have profile := MinorAxis.matches_of_prefix _ _ _ _ _ _ (setup_at T D Q s h hs).andE₂
  exact lt_congr (.eqRefl _) (MinorAxis.count_match _ _ _ _ _ _ profile) hi

theorem local_weight (T D Q b z s i : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (hs : Γ ⊢[PRAAx] lt s Q)
    (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    let t := entry T s
    Γ ⊢[PRAAx] localLeft (actions (sample T Q b z) D Q) D s i ≐
      MinorSubst.leftValue (source t b z) (mField t) (sField t) (vField t) (count D s) i := by
  intro t
  have a := (actions_at (sample T Q b z) D Q s hs).eqTrans (action_sample T Q b z s _ hs)
  have e := (setup_at T D Q s h hs).andE₂
  unfold localLeft
  ipra_rw [a,e] using [MinorSite.subst_weight]
  exact prefix_left _ (eField t) _ _ _ _ _ (digit_bound T D Q s i h hs hi)

/-- Every retained digit reads the left word polynomial at the sampled scalar. -/
theorem local_left_at (T D Q b z s i : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    let t := entry T s
    Γ ⊢[PRAAx] localLeft (actions (sample T Q b z) D Q) D s i ≐
      GaussianRationalHorner.evaluate (MinorSubst.wordPolynomial false b (nField t) (mField t)
        (sField t) (vField t) (count D s) i) z := by
  have lay := setup_at T D Q s h hs
  have fit := fits_of_prefix _ _ _ _ _ _ lay.andE₂ (valid_at _ _ _ ok hs)
  exact (local_weight T D Q b z s i h hs hi).eqTrans
    (MinorSubst.left_word_polynomial b z _ _ _ _ _ _ _ lay.andE₁ fit (digit_bound T D Q s i h hs hi))

theorem local_block (T D Q B w b z s : PTm n)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (fit : Γ ⊢[PRAAx] retainedFits Q B D w) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] localLeft (actions (sample T Q b z) D Q) D s (digit B w s) ≐
      atBlock T D B w b z s :=
  (local_left_at T D Q b z s _ h ok hs (retained_digit _ _ _ _ _ fit hs)).eqTrans
    (TerminalFillingPolynomialProduct.filling_polynomial_value _ _ _ _)

#print axioms digit_bound
#print axioms local_weight
#print axioms local_left_at
#print axioms local_block

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
