import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadStableSite
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteUniformRows

/-! Prove all local interpolation rows in iPRA, returning from the auxiliary lift to the original precision. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSource (records)
open MinorAxis (setup)
open ReplayLinear (inputs)
open VectorGrid (depth_lower)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem pointwise : Pointwise := by
  intro n Δ a P E V G C b s d z j hp hs hb shape ok label valid limited hj
  let k := succ P
  let H := sampleDepth a k s
  have high := high_coefficient a k E V G C b s d z j hp hs hb shape ok label valid limited hj
  have cap : Δ ⊢[PRAAx] le k (succ H) := le_trans (depth_lower k (sampleWidth a s) zero) (le_succ_self _)
  have eq := stable_site a k k H E V G C b s d z hp (le_succ_self k) cap hs hb shape ok label valid limited
  exact q_agree_trans hp (visible_of_rem _ _ _ _ hp (same_at _ _ _ _ j eq hj)) high

variable {Δ : List (Fm PTm 1)}

theorem replay_agreement (a : FamilyNetwork 1) (P E V G C b d z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hb : Δ ⊢[PRAAx] le b a.N)
    (shape : Δ ⊢[PRAAx] setup (records a.records E V G C a.m a.Q b) a.records a.Q)
    (ok : Δ ⊢[PRAAx] MinorSite.valid a.records a.Q)
    (h : Δ ⊢[PRAAx] labels a.records a.m a.Q) :
    let T := records a.records E V G C a.m a.Q b
    Δ ⊢[PRAAx] SourceEvaluation.replayAgreement a P b T (inputs a (succ P) b (unitInput a b) d z) d z :=
  uniform_of_pointwise pointwise a P E V G C b d z hp hb shape ok h

#print axioms pointwise
#print axioms replay_agreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
