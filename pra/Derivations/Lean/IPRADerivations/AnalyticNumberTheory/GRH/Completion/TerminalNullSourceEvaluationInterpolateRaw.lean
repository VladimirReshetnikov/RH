import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateBand

/-! Identify the projected lifted replay with the sum over ordinary determinants, conditional only on agreement of the completed local interpolation rows and structural hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 590000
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

variable {Δ : List (Fm PTm 1)} (a : FamilyNetwork 1)

def replayAgreement (P b T x d z : PTm 1) :=
  localRows a P T (siteVectors a (succ P) T b x) d z

theorem interpolate_raw (P b l T x d z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hl : Δ ⊢[PRAAx] lt l a.degree)
    (ok : Δ ⊢[PRAAx] MinorSite.valid a.records a.Q)
    (rows : Δ ⊢[PRAAx] replayAgreement a P b T x d z) :
    Δ ⊢[PRAAx] qAgrees a.p (succ P)
      (visibleNat (entry (liftMul a.p a.degree a.S (succ P) (a.commonFactor (succ P) b)
        (ReplaySource.rawValue a (succ P) T b x)) l))
      (expanded a P b l T d z) := by
  have e : Δ ⊢[PRAAx] lifted a P b (siteVectors a (succ P) T b x) ≐
      liftMul a.p a.degree a.S (succ P) (a.commonFactor (succ P) b)
        (ReplaySource.rawValue a (succ P) T b x) :=
    product_congr _ _ _ (.eqRefl (a.commonFactor (succ P) b)) (replay_product a (succ P) T b x hp)
  exact q_agree_congr (visible_congr (entry_congr e (.eqRefl l))) (.eqRefl _)
    (interpolate_network a P b l T (siteVectors a (succ P) T b x) d z hp hl ok rows)

theorem interpolate_records (P b l E V G C x d z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hl : Δ ⊢[PRAAx] lt l a.degree)
    (h : Δ ⊢[PRAAx] MinorAxis.setup (MinorSource.records a.records E V G C a.m a.Q b)
      a.records a.Q)
    (ok : Δ ⊢[PRAAx] MinorSite.valid a.records a.Q)
    (rows : Δ ⊢[PRAAx] replayAgreement a P b (MinorSource.records a.records E V G C a.m a.Q b)
      x d z) :
    let T := MinorSource.records a.records E V G C a.m a.Q b
    Δ ⊢[PRAAx] qAgrees a.p (succ P)
      (visibleNat (entry (liftMul a.p a.degree a.S (succ P) (a.commonFactor (succ P) b)
        (ReplaySource.rawValue a (succ P) T b x)) l))
      (determinantSum a P b l T b d z) :=
  q_agree_congr (.eqRefl _) (record_expanded a P b l E V G C b d z h ok)
    (interpolate_raw a P b l _ x d z hp hl ok rows)

#print axioms interpolate_raw
#print axioms interpolate_records

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
