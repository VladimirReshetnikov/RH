import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateJoin

/-! Group the lifted raw minors into one vector per record, including empty records. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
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

def rawSite (p F S H U x N m T D s : PTm n) :=
  rawProduct p F S H U x N m (sField (entry T s)) (vField (entry T s)) (count D s)
ipra_subst rawSite

def rawSiteBody : PTm 2 :=
  let a := fstT (fstT (var 1))
  let b := sndT (fstT (var 1))
  let c := fstT (sndT (var 1))
  let d := sndT (sndT (var 1))
  rawSite (fstT (fstT a)) (sndT (fstT a)) (fstT (sndT a)) (sndT (sndT a))
    (fstT b) (sndT b) (fstT c) (sndT c) (fstT d) (sndT d) (var 0)

def rawSites (p F S H U x N m T D Q : PTm n) :=
  sequence rawSiteBody Q (rawData p F S H U x N m T D)
ipra_subst rawSites

theorem raw_sites_at (p F S H U x N m T D Q s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] entry (rawSites p F S H U x N m T D Q) s ≐ rawSite p F S H U x N m T D s := by
  refine (sequence_decode rawSiteBody hs).eqTrans ?_
  ipra_eval [rawSiteBody,ReplaySource.rawData,ReplaySource.fillingData,subst_rawSite]

def rawPrefix (p F S H U x N m T D k : PTm n) :=
  rawProduct p F S H U x N m (sites T D k) (targets T D k) (width D k)
ipra_subst rawPrefix

theorem raw_prefix_zero (p F S H U x N m T D : PTm n) :
    Γ ⊢[PRAAx] rawPrefix p F S H U x N m T D zero ≐ unit (liftPacket p F S H) := by
  unfold rawPrefix
  ipra_rw [width_zero D] using [subst_rawProduct]
  exact ReplaySource.initial _ _ _ _ _ _

theorem raw_prefix_succ (p F S H U x N m T D k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] rawPrefix p F S H U x N m T D (succ k) ≐
      liftMul p F S H (rawPrefix p F S H U x N m T D k) (rawSite p F S H U x N m T D k) := by
  unfold rawPrefix
  ipra_rw [sites_succ T D k,targets_succ T D k,width_succ D k] using [subst_rawProduct]
  exact raw_join _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF

#print axioms raw_sites_at
#print axioms raw_prefix_zero
#print axioms raw_prefix_succ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
