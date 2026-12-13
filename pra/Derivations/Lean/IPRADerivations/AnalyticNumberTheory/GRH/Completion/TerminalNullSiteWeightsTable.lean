import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteWeightsValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceWeight

/-! Natural representatives of all active left weights at a site.
Only the local record and its number of columns enter the computation. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open Primes (prime)
open MinorAxis (setup nField mField sField vField subst_nField subst_mField subst_sField subst_vField)
open MinorSite (count subst_count localLeft)
open MinorSubst (wordFilling subst_wordFilling left_word_value left_word_labels power_specialization)
open MinorSource (active local_weight digit_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftWeight (q t b z r i : PTm n) :=
  weightValue q (wordFilling false (nField t) (mField t) (sField t) (vField t) r i) b r z
ipra_subst leftWeight

def leftWeightBody : PTm 2 :=
  let a := fstT (var 1)
  let d := sndT (var 1)
  leftWeight (fstT a) (sndT a) (fstT d) (fstT (sndT d)) (sndT (sndT d)) (var 0)

def leftWeights (p k T D _Q b z s : PTm n) :=
  sequence leftWeightBody (retainedSize D s)
    (pairT (pairT (pw p k) (entry T s)) (pairT b (pairT z (count D s))))
ipra_subst leftWeights

theorem left_weights_read (p k T D Q b z s i : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    Γ ⊢[PRAAx] entry (leftWeights p k T D Q b z s) i ≐
      leftWeight (pw p k) (entry T s) b z (count D s) i := by
  refine (sequence_decode leftWeightBody hi).eqTrans ?_
  ipra_eval [leftWeightBody,subst_leftWeight]

theorem left_weights_at (p k T D Q b z s i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] setup T D Q) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q)
    (hs : Γ ⊢[PRAAx] lt s Q) (hi : Γ ⊢[PRAAx] lt i (retainedSize D s)) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (entry (leftWeights p k T D Q b z s) i))
      (localLeft (active T D Q b (visibleNat z)) D s i) := by
  have a := MinorAxis.setup_at T D Q s h hs
  have f := MinorAxis.fits_of_prefix _ _ _ _ _ _ a.andE₂ (MinorSite.valid_at _ _ _ ok hs)
  have j := digit_bound T D Q s i h hs hi
  refine q_agree_congr (visible_congr (left_weights_read _ _ _ _ _ _ _ _ _ hi).eqSymm)
    (local_weight T D Q b (visibleNat z) s i h hs hi).eqSymm ?_
  refine q_agree_congr (.eqRefl _) ((left_word_value _ _ _ _ _ _ _ _ a.andE₁ f j).eqTrans
    (power_specialization _ _ _ _ _ (left_word_labels _ _ _ _ _ _ _ a.andE₁ f j))).eqSymm ?_
  exact weight_value _ _ _ _ _ _ hp

#print axioms left_weights_read
#print axioms left_weights_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
