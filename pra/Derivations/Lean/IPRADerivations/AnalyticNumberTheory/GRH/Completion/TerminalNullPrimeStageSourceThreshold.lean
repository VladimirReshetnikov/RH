import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStagePriceBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStagePaidCoverage
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageAugmented

/-! # Both thresholds for one filling of the original source

Use the source multiplier and the same signed threshold at every stage.
The prime-power columns pay with a share of the input power. Coverage
at the actual multiplier removes this credit for an ordinary row. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GradedExponential (collisionCredit)
open TerminalNullFrame (slotCost)
open TerminalNullFrame.SiteRead (tableBounds exactCounts)
open TerminalNullFrame.LiftSubst.Theta (CurveBranch)
open TerminalOriginalPrimeLoss (smallNonsplit liftMultiplier)
open Totient (phi)
open private boost from
  IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexSupport
open private chosen_guards from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

variable (z : SourceData) {Γ : List (Fm PTm 1)}

theorem cleared_stage_loss (p : PTm 1)
    (active : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one)
    (places : Γ ⊢[PRAAx] phi z.conductor ≐ z.placeCount) :
    let U := phi z.conductor*(z.near*z.base)
    let X := z.baseLogNum*z.baseLogNum
    Γ ⊢[PRAAx] p*inst2 z.signed.neg p (var 0) ≐
      two*fact z.far*(two*U*X*liftMultiplier z.lifts p) := by
  intro U X
  refine (z.cleared_loss p active).eqTrans (congrMul (.eqRefl _) ?_)
  unfold halfLoss U X
  ipra_rw [places]
  ipra_ring

theorem stage_thresholds (p : PTm 1) (branch : CurveBranch) (h j g marks t r V G Z : PTm 1)
    (active : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ one)
    (bounds : Γ ⊢[PRAAx] z.stagePriceBounds h j g)
    (small : branch = .ramified →
      (Γ ⊢[PRAAx] le (p*z.lifts) z.near ⋏ le (p*z.lifts*succ z.rank) z.far)) :
    let a := z.primeStage p branch h j g marks t
    let Q := phi z.conductor
    let w := collisionCredit p (Q*(z.near*z.base))
    let d := a.traceDegree r V a.rank G Z
    let cost := slotCost p Q a.rank d
    (Γ ⊢[PRAAx] a.valid) →
    (Γ ⊢[PRAAx] tableBounds V r Q a.rank) →
    (Γ ⊢[PRAAx] exactCounts V a.counts Q a.rank) →
    (Γ ⊢[PRAAx] zle (z.primeThreshold p - ZT.ofNat w) (a.lower cost zero) ⋏
      (a.earlyCovered z.lifts (liftMultiplier z.lifts p) ⟶
        zle (z.primeThreshold p) (a.lower cost zero))) := by
  intro a Q w d cost ok columns hist
  let L := z.lifts
  let H := z.baseLogDen*z.baseLogDen
  let X := z.baseLogNum*z.baseLogNum
  let Y := inst2 z.signed.neg p (var 0)
  let R := liftMultiplier L p
  unfold stagePriceBounds at bounds
  ipra_rcases bounds as ⟨hq,hd,places,hL,hlN,hF,hN,sites,rankSize,scale,base,level,size,offset⟩
  have hp := le_of_lt (chosen_guards _ _ _ active).andE₂
  have hH := Common.one_le_mul _ _ hF hF
  have positive := boost L p hL
  have loss := z.cleared_stage_loss p active places
  have plain := a.plain_price L R R H X r V G Z ok hN sites rankSize scale base hp hL hlN
    positive (le_refl R) level small columns hist size offset
  refine .andI (a.augmented_threshold r V G Z L H X Y R ok hq hd hp hN sites rankSize scale
    base hL hlN hH positive level small columns hist size offset loss) ?_
  ipra_enter [early] with [ok,hq,hd,hp,hL,hH,loss,plain]
  have result := a.threshold_le L H Y _ R cost zero (ZT.ofNat zero)
    ok hq hd hp hL hH early loss plain
  change _ ⊢[PRAAx] zle (a.commonThreshold L H Y) (a.lower cost zero)
  ipra_zle zsl result

#print axioms cleared_stage_loss
#print axioms stage_thresholds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalOriginalPrimeExponent.SourceData
