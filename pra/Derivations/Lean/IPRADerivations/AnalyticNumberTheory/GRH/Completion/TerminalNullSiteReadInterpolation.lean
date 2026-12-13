import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteReadAgreement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteCanonicalNetwork

/-! From the bounded selectors alone, compare each coordinate of the replay with the determinant sum in iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open MinorSource (records)
open ReplayLinear (inputs)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem valid_of_labels (D m Q : PTm n) (h : Γ ⊢[PRAAx] labels D m Q) :
    Γ ⊢[PRAAx] MinorSite.valid D Q := by
  unfold MinorSite.valid
  ipra_enter [hs] with [h] using [subst_labels,MinorSite.subst_diagram,MinorSite.subst_count,
    TerminalFillingProductAction.subst_fillingValid]
  exact (labels_at _ _ _ _ h hs).andE₂.andE₁.andE₂.andE₁

variable {Δ : List (Fm PTm 1)}

theorem full_interpolation (a : FamilyNetwork 1) (V b G C P d z l : PTm 1)
    (hp : Δ ⊢[PRAAx] prime a.p) (hb : Δ ⊢[PRAAx] le b a.N)
    (ok : Δ ⊢[PRAAx] tableBounds V a.m a.Q b)
    (hl : Δ ⊢[PRAAx] lt l (fullNetwork a V b).degree) :
    let A := fullNetwork a V b
    let T := records A.records (fullLabels A.m A.Q) V G C A.m A.Q b
    let x := inputs A (succ P) b (unitInput A b) d z
    Δ ⊢[PRAAx] qAgrees A.p (succ P)
      (visibleNat (entry (liftMul A.p A.degree A.S (succ P) (A.commonFactor (succ P) b)
        (ReplaySource.rawValue A (succ P) T b x)) l))
      (SourceEvaluation.determinantSum A P b l T b d z) := by
  intro A T x
  have lab := full_labels V a.m a.Q b ok
  have shape := full_setup V a.m a.Q b G C ok
  have valid := valid_of_labels _ _ _ lab
  exact SourceEvaluation.interpolate_records A P b l (fullLabels A.m A.Q) V G C x d z hp hl
    shape valid (replay_agreement A P (fullLabels A.m A.Q) V G C b d z hp hb shape valid lab)

#print axioms valid_of_labels
#print axioms full_interpolation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SiteRead
