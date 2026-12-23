import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCombinedPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountIndexRows
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalMargin

/-! # The explicit index charge at the determinant cutoff

The chart's own determinant may have a different numerator and
denominator. Scan the actual index table at the requested length. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open Products (fact)
open TerminalEmbeddingSource (fees)
open TerminalGainCofinalSource (data)
open TerminalGainFold (weighted)
open TerminalGainPrice (at_variable)
open TerminalGainWeight (column column_reads)
open TerminalIndexCofinal (copiesAt read_at)
open TerminalIndexTable (assigned table)
open TerminalLocalHeight (Chart)
open TerminalRateAccount (scale_positive)
open TerminalRateClearing (denominator)
open TerminalRateSchedule (price window scheduled)
open TerminalRateVolumeBalance (indexAt)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)}

theorem chart_index_at_price (s : Inputs) (t B I p demand N v d T : PTm 1) (a : Chart)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (clear : Γ ⊢[PRAAx] le one a.clearing)
    (fit : Γ ⊢[PRAAx] le T (copiesAt s t B v d)) :
    let x := cutoffCoordinate
    let z := data s x t B p
    let c := price s x t B p I demand N
    a.index = table z a.power T →
    (Γ ⊢[PRAAx] window z) → (Γ ⊢[PRAAx] le (count z) N) →
    (Γ ⊢[PRAAx] zle (stackPrice a N (denominator s x t B) c.mesh c.horizon a.index)
      (ZT.ofNat (indexAt s t B v d))) := by
  intro x z c index win long
  let D := denominator s x t B
  let ℓ := TerminalAmountReserve.level s x t B
  let M := c.mesh
  let L := c.horizon
  let w := column M L
  let e := fees a.index one a.degree
  have caps := assigned z a.power T a.degree N (scale_positive (Γ := Γ) s x t B p)
  rw [← index] at caps
  have read := column_reads (Γ := Γ) M L N (var 0)
  rw [at_variable M,at_variable L] at read
  have sum := TerminalIndexLossScan.scan e z.signed.neg w _ _ _ _ _ _ read caps
  have paid := scheduled s x t B p I demand N left right sources large hB win
  have tail := TerminalIndexLossTail.estimate z M L N win.andE₁ long paid.andE₂.andE₂.andE₂.andE₂.andE₁
  have logs := cofinal_margin s x t B p sources.andE₁ sources.andE₂ large hB
  have hF : Γ ⊢[PRAAx] le one z.baseLogDen := factorial_positive _
  have hL : Γ ⊢[PRAAx] le one z.baseLogNum :=
    le_trans (Common.one_le_mul _ _ (Common.one_le_succ (num 99)) hF) logs.andE₂
  have scale := TerminalRateVolumeScale.cofinal s x t B p right sources.andE₁ sources.andE₂ large hB hL
  have cost : Γ ⊢[PRAAx] zle (stackPrice a N D M L a.index) (ZT.ofNat (T*ℓ)) :=
    TerminalIndexLossScale.settle D (fact L) T a.clearing (fact z.far) z.placeCount
      (z.near*z.base) z.baseLogNum z.baseLogDen ℓ _ ((weighted e w).sum N (var 0))
      (Common.one_le_mul _ _ clear (factorial_positive L)) (factorial_positive z.far) hF sum tail scale
  refine IntOrder.zle_trans cost ?_
  ipra_zle [ℓ,x] 𝔞 ℓ*sl fit with -natEq (read_at (Γ := Γ) s t B v d)

#print axioms chart_index_at_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
