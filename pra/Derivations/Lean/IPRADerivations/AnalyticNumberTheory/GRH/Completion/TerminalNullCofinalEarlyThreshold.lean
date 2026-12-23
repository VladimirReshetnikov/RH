import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalStageCases
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSourceThreshold

/-! # The unmarked thresholds at a cofinal stage

Both branches use the same filling and slot cost. An inert prime with
a short odd hit can still use the threshold with credit on the auxiliary
columns. The companion marked calculation is needed on the other columns
in that case. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open LeanProofs.IPRA.Analysis.GradedExponential (collisionCredit)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadBesselScale (halfGap)
open TerminalNullChoice.Stage (rankIncrement)
open TerminalNullFrame (slotCost)
open TerminalNullFrame.SiteRead (tableBounds exactCounts)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier)
open Totient (phi)

variable {Γ : List (Fm PTm 1)}

theorem cofinal_zero_thresholds (s : Inputs) (x t B P j p r V G Z : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (step : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (hj : Γ ⊢[PRAAx] lt j (data s x t B P).lifts)
    (active : Γ ⊢[PRAAx] smallNonsplit s.twist p (data s x t B P).far ≐ one)
    (cut : StageCutoff Γ (data s x t B P) p (rankIncrement x) j (halfGap x) :=
      .standard (data s x t B P) p (rankIncrement x) j (halfGap x)) :
    let z := data s x t B P
    let L := z.lifts
    let h := rankIncrement x
    let g := halfGap x
    let T := cut.last
    let a := z.primeStage p .inert h j g zero T
    let b := z.primeStage p .ramified h j g zero T
    let Q := phi z.conductor
    let w := collisionCredit p (Q*(x*z.base))
    let k := z.primeThreshold p
    let cost := slotCost p Q a.rank (a.traceDegree r V a.rank G Z)
    (Γ ⊢[PRAAx] tableBounds V r Q a.rank) →
    (Γ ⊢[PRAAx] exactCounts V a.counts Q a.rank) →
    (Γ ⊢[PRAAx] (a.valid ⋏ zle (k - ZT.ofNat w) (a.lower cost zero) ⋏
        (((liftMultiplier L p ≐ L) ⋎ OppositeOrder.test p z.modulus L) ⟶ zle k (a.lower cost zero))) ⋎
      (b.valid ⋏ zle k (b.lower cost zero))) := by
  intro z L h g T a b Q w k cost columns hist
  ipra_rcases cofinal_stage_cases s x t B P j p zero srcF srcG large hB orig step res hj active cut
    as ⟨_,_,bounds,stages⟩
  ipra_cases stages as [ok,ram] with [active,bounds,columns,hist]
  · have both := z.stage_thresholds p .inert h j g zero T r V G Z active bounds
      (by intro impossible; cases impossible) ok columns hist
    refine .orI₁ (.andI ok (.andI both.andE₁ ?_))
    ipra_enter [gate] with [ok,bounds,both]
    unfold TerminalOriginalPrimeExponent.SourceData.stagePriceBounds at bounds
    ipra_rcases bounds as ⟨hq,hd,_,hL,_⟩
    exact both.andE₂.impE (a.inert_paid_coverage L ok rfl hq hd hL gate)
  ipra_rcases ram as ⟨ok,early,small⟩
  have both := z.stage_thresholds p .ramified h j g zero T r V G Z active bounds
    (fun _ => small) ok columns hist
  exact .orI₂ (.andI ok (both.andE₂.impE (b.covered_at_rate (zero_le _) early)))

#print axioms cofinal_zero_thresholds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource
