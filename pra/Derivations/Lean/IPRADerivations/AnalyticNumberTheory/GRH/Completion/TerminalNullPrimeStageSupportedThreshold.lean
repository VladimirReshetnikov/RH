import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSlots
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageSupport
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageThreshold

/-! # A single lower bound for the normalized inert contribution

At a short hit the marked sites need a residual payment. After removing
the two diagonal counts, the remaining charge comes from the supported
columns, the slots, and a uniform denominator at every site. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Foundations.LeastExponent (leastExponent least_exponent_found)
open EvenPowerSupport (supportTable supportCount)
open PrimeRemainderPlaceWeights (offWeight)
open PrimeRemainderAdmissibleMultiple (weightBase)
open SiteRead (tableBounds exactCounts)
open TerminalNullChoice.Stage (columnOffset boxOffset)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

theorem supported_threshold (t V G Z L H X Y R v i M : PTm n)
    (ok : Γ ⊢[PRAAx] a.valid) (inert : a.branch = .inert)
    (hq : Γ ⊢[PRAAx] le one a.q) (hd : Γ ⊢[PRAAx] dvd a.q a.D)
    (hp : Γ ⊢[PRAAx] le a.p a.N)
    (marks : Γ ⊢[PRAAx] a.marks ≐ supportTable a.p a.q (succ i) a.D M)
    (short : Γ ⊢[PRAAx] lt (pw a.p i) L)
    (hN : Γ ⊢[PRAAx] le (num 4) a.N) (sites : Γ ⊢[PRAAx] le a.D a.N)
    (rankSize : Γ ⊢[PRAAx] le a.rank a.N)
    (scale : Γ ⊢[PRAAx] le (pw a.N (num 13)) a.b)
    (base : Γ ⊢[PRAAx] a.b ≐ weightBase a.D a.N)
    (cube : Γ ⊢[PRAAx] le (L*L*L) a.N)
    (hH : Γ ⊢[PRAAx] le one H) (positive : Γ ⊢[PRAAx] le one R)
    (rate : Γ ⊢[PRAAx] le v R) (level : Γ ⊢[PRAAx] le (num 11*H) X)
    (early : Γ ⊢[PRAAx] a.earlyCovered L v)
    (columns : Γ ⊢[PRAAx] tableBounds V t (phi a.D) a.rank)
    (hist : Γ ⊢[PRAAx] exactCounts V a.counts (phi a.D) a.rank) :
    let Q := phi a.D
    let B := columnOffset a.m a.h a.j a.g
    let J := boxOffset a.m a.h a.j a.g
    let U := Q*(a.x*a.b)
    let r := leastExponent a.p L
    let u := succ a.j*(Q*r*monus a.h one)
    let d := a.traceDegree t V a.rank G Z
    let cost := slotCost a.p Q a.rank d + Q*u
    let residual := r*(offWeight a.x a.N a.b+B)*supportCount a.p a.q (succ i) a.D M
    (Γ ⊢[PRAAx] le (L*(a.b+B)) (a.x*a.b)) →
    (Γ ⊢[PRAAx] le (a.N*L*(B+J)) (a.x*a.b)) →
    (Γ ⊢[PRAAx] le (a.N*L*L*B) (a.x*a.b)) →
    (Γ ⊢[PRAAx] a.p*Y ≐ two*fact a.N*(two*U*X*R)) →
    (Γ ⊢[PRAAx] zle (a.commonThreshold L H Y) (a.lower cost residual)) := by
  intro Q B J U r u d cost residual size offset overhead loss
  have hL := le_trans (Common.one_le_succ _) short
  have hLN := le_trans (le_congr (one_mul L) (.eqRefl _)
    (mul_le_mul_right L (Common.one_le_mul _ _ hL hL))) cube
  have hr := le_trans (least_exponent_found a.p L ok.andE₁.andE₁).andE₂ hLN
  have hJ : Γ ⊢[PRAAx] le J (a.x*a.b) := le_trans (le_add_left J B)
    (le_trans (le_congr (one_mul _) (.eqRefl _)
      (mul_le_mul_right _ (Common.one_le_mul _ _ (le_trans hL hLN) hL))) offset)
  have slots := a.slots_and_denominator L r t V G Z ok hN sites rankSize hJ scale base hp hLN hr
    columns hist
  have price := a.support_price L v R H X i M cost residual cost (ZT.ofNat zero)
    ok inert marks short hp cube positive rate level size offset overhead slots (by
      change Γ ⊢[PRAAx] zle (ZT.ofNat (residual+cost)-ZT.ofNat zero) (ZT.ofNat (residual+cost))
      ipra_zle 0)
  have result := a.threshold_le L H Y _ v cost residual (ZT.ofNat zero)
    ok hq hd hp hL hH early loss price
  ipra_zle zsl result

#print axioms supported_threshold

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
