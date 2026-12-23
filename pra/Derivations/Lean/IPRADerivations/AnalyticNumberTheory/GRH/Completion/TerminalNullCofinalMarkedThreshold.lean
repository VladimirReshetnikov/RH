import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalStageCases
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullInertCoverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalMarkedRoom

/-! # Alternatives for the original threshold at a cofinal stage

At an inert prime the auxiliary columns always have the bound with
credit. For the other columns either the unmarked row has the full
bound or the marked row has it after the two diagonal counts and the
orbit factors are included. The same input list table works at every
stage. The valuation estimates still require a theta comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open LeanProofs.IPRA.Analysis.GradedExponential (collisionCredit)
open LeanProofs.IPRA.Foundations.PowerCutoff (cutoff)
open ModularArithmetic.OppositeResidueLists (minusList)
open PrimeRemainderAdmissibleConductor (nearRank_dvd_conductor)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadBesselScale (halfGap)
open TerminalNullChoice.Stage (rankIncrement)
open TerminalNullFrame (slotCost)
open TerminalNullFrame.SiteRead (tableBounds exactCounts)
open TerminalOriginalPrimeLoss (smallNonsplit)
open Totient (phi)
open private leastExponent from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks

variable {Γ : List (Fm PTm 1)}

theorem cofinal_marked_thresholds (s : Inputs) (x t B P j p W r V G Z : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (step : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (hj : Γ ⊢[PRAAx] lt j (data s x t B P).lifts)
    (active : Γ ⊢[PRAAx] smallNonsplit s.twist p (data s x t B P).far ≐ one) :
    let z := data s x t B P
    let L := z.lifts
    let h := rankIncrement x
    let g := halfGap x
    let T := cutoff z.far p
    let a := z.primeStage p .inert h j g zero T
    let b := z.primeStage p .ramified h j g zero T
    let Q := phi z.conductor
    let w := collisionCredit p (Q*(x*z.base))
    let k := z.primeThreshold p
    let cost := slotCost p Q a.rank (a.traceDegree r V a.rank G Z)
    let o := OppositeOrder.order p z.modulus
    let i := half o
    (Γ ⊢[PRAAx] tableBounds V r Q a.rank) →
    (Γ ⊢[PRAAx] exactCounts V a.counts Q a.rank) →
    (Γ ⊢[PRAAx] lt two z.modulus ⋏ minusList z.modulus z.places ⋏
      ((a.valid ⋏ zle (k - ZT.ofNat w) (a.lower cost zero) ⋏
        (zle k (a.lower cost zero) ⋎
          (neg (dvd L (p+one)) ⋏ (o ≐ succ (two*i)) ⋏ lt (pw p (two*i)) L ⋏
            dvd z.modulus (pw p (succ (two*i))+one) ⋏ a.shortFacts L i W ⋏
            zle k (a.markedLower L i W r V G Z)))) ⋎
       (b.valid ⋏ zle k (b.lower cost zero)))) := by
  intro z L h g T a b Q w k cost o i columns hist
  ipra_rcases cofinal_stage_cases s x t B P j p zero srcF srcG large hB orig step res hj active
    as ⟨rd,minus,bounds,stages⟩
  have room := cofinal_marked_room s x t B P j srcF srcG (le_trans (le_add_right _ _) large) hB hj
  refine .andI rd.andE₂.andE₂.andE₁ (.andI minus ?_)
  ipra_cases stages as [ok,ram] with [active,bounds,room,columns,hist]
  · have both := z.stage_thresholds p .inert h j g zero T r V G Z active bounds
      (by intro impossible; cases impossible) ok columns hist
    refine .orI₁ (.andI ok (.andI both.andE₁ ?_))
    have hL := bounds.andE₂.andE₂.andE₂.andE₁
    have alternatives := a.inert_row_cases (leastExponent (num 4) x) W ok rfl
      bounds.andE₁ bounds.andE₂.andE₁ (nearRank_dvd_conductor s.leftModulus x)
    ipra_cases alternatives as [full,rest] with [ok,hL,both,active,bounds,room,columns,hist]
    · exact .orI₁ (both.andE₂.impE (a.paid_coverage L ok hL (.orI₁ full.andE₁)))
    ipra_cases rest.andE₂ as [early,rare] with [ok,hL,both,active,bounds,room,columns,hist]
    · exact .orI₁ (both.andE₂.impE (a.paid_coverage L ok hL (.orI₂ early)))
    have hit := rare.andE₂.andE₁
    have facts := rare.andE₂.andE₂
    have paid := z.marked_threshold p h j g T i W r V G Z active bounds room hit.andE₂.andE₁
      facts columns hist
    exact .orI₂ (.andI rare.andE₁ (.andI hit.andE₁ (.andI hit.andE₂.andE₁
      (.andI hit.andE₂.andE₂ (.andI facts paid)))))
  ipra_rcases ram as ⟨ok,early,small⟩
  have both := z.stage_thresholds p .ramified h j g zero T r V G Z active bounds
    (fun _ => small) ok columns hist
  exact .orI₂ (.andI ok (both.andE₂.impE (b.covered_at_rate (zero_le _) early)))

#print axioms cofinal_marked_thresholds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource
