import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateFold

/-! Joining the selector and target lists multiplies their lifted replay products exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 560000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueAlgebra (product_congr product_fold_congr_bounded)
open Primes (prime)
open Fermat (subst_prime)
open MinorAxis (sField vField subst_sField subst_vField)
open MinorSite (count subst_count)
open MinorSource (width width_zero width_succ sites sites_succ targets targets_succ
  subst_width subst_sites subst_targets join subst_join join_left join_right)
open ReplaySource (rawProduct subst_rawProduct rawData subst_rawData)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem same_raw (p F S H U x N m A B C D i j : PTm n)
    (e : Γ ⊢[PRAAx] entry A i ≐ entry C j) (h : Γ ⊢[PRAAx] entry B i ≐ entry D j) :
    Γ ⊢[PRAAx] inst2 ReplaySource.rawBody i (rawData p F S H U x N m A B) ≐
      inst2 ReplaySource.rawBody j (rawData p F S H U x N m C D) := by
  refine (ReplaySource.raw_body_at _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (ReplaySource.raw_body_at _ _ _ _ _ _ _ _ _ _ _).eqSymm
  ipra_rw [e,h] using [ReplaySource.subst_minor]

theorem raw_join (p F S H U x N m A B r C D s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] rawProduct p F S H U x N m (join A r C s) (join B r D s) (r+s) ≐
      liftMul p F S H (rawProduct p F S H U x N m A B r) (rawProduct p F S H U x N m C D s) := by
  let y := rawData p F S H U x N m (join A r C s) (join B r D s)
  let z := rawData p F S H U x N m C D
  have tail : Γ ⊢[PRAAx] suffixEntries ReplaySource.rawBody ReplaySource.rawBody r s y z := by
    unfold suffixEntries y z
    ipra_enter [hi] using [subst_rawData,subst_join]
    exact same_raw _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (join_right _ _ _ _ _ hi) (join_right _ _ _ _ _ hi)
  refine (split_fold _ _ _ _ S H r s y z hp hF tail).eqTrans (product_congr _ _ _ ?_ (.eqRefl _))
  unfold y
  apply product_fold_congr_bounded ReplaySource.rawBody ReplaySource.rawBody
  ipra_enter [hi] using [subst_rawData,subst_join]
  exact same_raw _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (join_left _ _ _ _ _ hi) (join_left _ _ _ _ _ hi)

#print axioms same_raw
#print axioms raw_join

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
