import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalPrimeCases
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalEarlyThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCofinalMarkedRoom

/-! # The same prime choice at every lift

Ordinary and ramified primes use the unmarked row. In the short case
the unmarked row keeps its auxiliary bound and the orbit correction
uses the same hit index at every lift. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource

open_ipra
open LeanProofs.IPRA.Analysis.GradedExponential (collisionCredit)
open ModularArithmetic.OppositeResidueLists (minusList)
open PrimeRemainderAdmissibleConductor (nearRank_dvd_conductor)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadBesselScale (halfGap)
open TerminalNullChoice.Stage (rankIncrement)
open TerminalNullFrame (slotCost)
open TerminalNullFrame.SiteRead (tableBounds exactCounts)
open Totient (phi)
open private leastExponent from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks

variable {Γ : List (Fm PTm 1)}

private theorem side_of_valid {n : ℕ} {Δ : List (Fm PTm n)}
    (a : TerminalNullFrame.PrimeStage n) (ok : Δ ⊢[PRAAx] a.valid) :
    Δ ⊢[PRAAx] a.branchCondition := by
  unfold TerminalNullFrame.PrimeStage.valid at ok
  ipra_rcases ok as ⟨_,_,_,_,_,_,_,_,_,_,_,side⟩
  exact side

theorem fixed_stage (s : Inputs) (u t B P p j W r V G Z : PTm 1)
    (cfg : Γ ⊢[PRAAx] activeData s u t B P p)
    (hj : Γ ⊢[PRAAx] lt j (data s u t B P).lifts)
    (cut : StageCutoff Γ (data s u t B P) p (rankIncrement u) j (halfGap u) :=
      .standard (data s u t B P) p (rankIncrement u) j (halfGap u)) :
    let z := data s u t B P
    let L := z.lifts
    let h := rankIncrement u
    let g := halfGap u
    let T := cut.last
    let a := z.primeStage p .inert h j g zero T
    let b := z.primeStage p .ramified h j g zero T
    let Q := phi z.conductor
    let w := collisionCredit p (Q*(u*z.base))
    let k := z.primeThreshold p
    let cost := slotCost p Q a.rank (a.traceDegree r V a.rank G Z)
    let i := half (OppositeOrder.order p z.modulus)
    (Γ ⊢[PRAAx] tableBounds V r Q a.rank) →
    (Γ ⊢[PRAAx] exactCounts V a.counts Q a.rank) →
    (Γ ⊢[PRAAx] lt two z.modulus ⋏ minusList z.modulus z.places ⋏
      ((p ≐ z.twist) ⟶ b.valid ⋏ zle k (b.lower cost zero)) ⋏
      (neg (p ≐ z.twist) ⟶ a.valid ⋏ zle (k - ZT.ofNat w) (a.lower cost zero) ⋏
        (ordinaryRate z p ⟶ zle k (a.lower cost zero)) ⋏
        (shortRate z p ⟶ a.shortFacts L i W ⋏ zle k (a.markedLower L i W r V G Z)))) := by
  intro z L h g T a b Q w k cost i columns hist
  unfold activeData at cfg
  ipra_rcases cfg as ⟨srcF,srcG,large,hB,orig,step,res,active⟩
  ipra_rcases cofinal_stage_cases s u t B P j p zero srcF srcG large hB orig step res hj active cut
    as ⟨rd,minus,bounds,_⟩
  have room := cofinal_marked_room s u t B P j srcF srcG (le_trans (le_add_right _ _) large) hB hj
  have both := cofinal_zero_thresholds s u t B P j p r V G Z srcF srcG large hB orig step res
    hj active cut columns hist
  refine .andI rd.andE₂.andE₂.andE₁ (.andI minus ?_)
  ipra_cases both as [inert,ram] with [active,bounds,room,columns,hist]
  · ipra_rcases inert as ⟨ok,credit,full⟩
    have notRam := (side_of_valid a ok).andE₁
    refine .andI (.impI (.botE _ (notRam.wk.impE .hyp0))) (.impI (Prf.wk ?_))
    refine .andI ok (.andI credit (.andI (.impI (full.wk.impE (Prf.andE₂ .hyp0))) ?_))
    ipra_enter [rare] with [ok,active,bounds,room,columns,hist]
    unfold shortRate at rare
    ipra_rcases rare as ⟨_,miss,_,short,hit⟩
    have facts := a.short_hit (leastExponent (num 4) u) i W ok rfl bounds.andE₁ bounds.andE₂.andE₁
      miss (nearRank_dvd_conductor s.leftModulus u) short hit
    exact .andI facts (z.marked_threshold p h j g T i W r V G Z active bounds room short facts columns hist)
  have same := (side_of_valid b ram.andE₁).andE₁
  exact .andI (.impI ram.wk) (.impI (.botE _ (Prf.impE .hyp0 same.wk)))

#print axioms fixed_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainCofinalSource
