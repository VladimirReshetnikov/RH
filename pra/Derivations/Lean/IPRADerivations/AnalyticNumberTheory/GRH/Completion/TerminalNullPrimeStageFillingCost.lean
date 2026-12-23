import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeLiveFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteLiveUsable
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripGrade

/-! # Charge the filling that produces the changed entry

A nonzero entry supplies a nonzero coefficient and hence distinct
labels within each column. The row selections must agree along the
permutations, but the fillings at opposite sites can be unrelated. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 9800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.PermutationIncidence (exchangeFamily)
open RationalPrimeValuation (nonzero)
open SiteRead (tableBounds exactCounts fullLabels aligned usable_of_live charge_sum)
open MinorSource (records width)
open MinorBudget (rowTotal tailTotal total chargeBody)
open SourceEvaluation (fillings)
open ReplayLinear (tariffsAt)
open Totient (phi)

variable {Γ : List (Fm PTm 1)} (a : PrimeStage 1)

def fillingCost (S t V : PTm 1) :=
  let A := a.network S t V a.rank
  total chargeBody A.records (tariffsAt A a.rank) V A.Q

theorem charge_of_nonzero (S t V G Z d X i U J k r : PTm 1) (L : PTm 2)
    (columns : Γ ⊢[PRAAx] tableBounds V t (phi a.D) a.rank)
    (hist : Γ ⊢[PRAAx] exactCounts V a.counts (phi a.D) a.rank)
    (sel : Γ ⊢[PRAAx] aligned a.marks U J k (phi a.D) r) :
    let A := a.network S t V a.rank
    let T := records A.records (fullLabels t A.Q) V G Z t A.Q a.rank
    let F := fillings T A.records A.Q
    let R := A.changedRow F (width A.records A.Q) d X L
    (Γ ⊢[PRAAx] A.permutation) →
    (Γ ⊢[PRAAx] exchangeFamily A.forward a.marks U A.Q A.r) →
    (Γ ⊢[PRAAx] lt i A.words) →
    (Γ ⊢[PRAAx] nonzero (entry R i)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (a.fillingCost S t V))
      (ZT.ofNat (rowTotal U V J k A.Q) - ZT.ofNat (rowTotal a.marks V J k A.Q) +
        ZT.ofNat (tailTotal a.marks a.counts r a.rank A.Q))) := by
  intro A T F R perm swap hi nz
  have live := A.live_filling (fullLabels t A.Q) V G Z t a.rank d X i L hi nz
  have ok := usable_of_live a.marks columns live
  have pos : Γ ⊢[PRAAx] le one A.r := by
    change Γ ⊢[PRAAx] le one (a.branch.count a.t)
    cases a.branch <;> exact Common.one_le_succ _
  have charge := charge_sum t perm swap pos sel ok hist
  change Γ ⊢[PRAAx] le (rowTotal a.marks V J k A.Q + a.fillingCost S t V)
    (rowTotal U V J k A.Q + tailTotal a.marks a.counts r a.rank A.Q) at charge
  ipra_zle sl charge

#print axioms charge_of_nonzero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
