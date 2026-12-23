import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeHeight

/-! # Paying the chart cap from two signed heights and two column estimates

The two heights use the prime range of the actual norm. Preserve the
direction debit in the long volume until the final addition. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GammaEulerMesh (factorial_positive)
open Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SignedPrimeHeight (Scale bound)
open TerminalEmbeddingSource (fees)
open TerminalGainCofinalSource (data)
open TerminalGainWeight (column)
open TerminalLocalHeight (Chart)
open TerminalLongFormBudget (rankFactor completionCost)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalRateClearing (denominator)
open TerminalRateDirection (amount)
open TerminalRateExactFees (Arch)
open TerminalRateHeckeBudget (budget lift volumeRow)
open TerminalRateVolumeCancellation (of_separate)

variable {Γ : List (Fm PTm 1)}

def chartScale (a : Chart) (z : SourceData) (N D E M L : PTm 1) : Scale :=
  ⟨D,fact z.far*E,fact L,a.clearing,N,column M L⟩

theorem chart_cap_of_heights (s : Inputs) (t B I M L N r v : PTm 1) (a : Chart) (q : Arch)
    (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (hv : Γ ⊢[PRAAx] le one v)
    (clear : Γ ⊢[PRAAx] le one a.clearing)
    (missing : Γ ⊢[PRAAx] le a.auxiliary (monus v r)) :
    let x := cutoffCoordinate
    let p := TerminalGainArchCofinal.level s x t I
    let z := data s x t B p
    let D := denominator s x t B
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact z.far*E*fact L
    let ℓ := TerminalAmountReserve.level s x t B
    let Δ := amount s x t B I M L
    let β := budget D T z.lifts z.rank ℓ
    let H := lift T z.placeCount z.lifts z.base z.far (auxiliaryRank x) z.rank β Δ
    let g := chartGeometry s t B I M L r v
    let P := chartScale a z N D E M L
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*fact L)*q.covolume) g.covolume) →
    (Γ ⊢[PRAAx] zle q.short (ZT.ofNat (rankFactor z.far z.base*ℓ))) →
    (Γ ⊢[PRAAx] bound P q.gamma (fees a.gamma one a.degree) (ZT.ofNat (T*z.base))) →
    (Γ ⊢[PRAAx] bound P q.volume (volumeRow a)
      (ZT.ofNat v*(ZT.ofNat (T*z.base)+ZT.ofNat z.lifts*H))) →
    (Γ ⊢[PRAAx] zle ((chartStackBudget a N D M L q).arch a.auxiliary) (chartCap a N D M L g)) := by
  intro x p z D E T ℓ Δ β H g P cov short gamma volume
  let b := chartStackBudget a N D M L q
  have hf : Γ ⊢[PRAAx] le one (fullCount s.leftModulus x) :=
    CenteredGeometricPrimeModelGuard.totient_positive _
      (SpreadWeightLogNear.far_cutoff_guards s x t sources.andE₁ sources.andE₂ places).andE₂.andE₁
  have ht : Γ ⊢[PRAAx] le one T := Common.one_le_mul _ _
    (Common.one_le_mul _ _ (factorial_positive _) (Common.one_le_two_mul _ hf)) (factorial_positive L)
  have scalar := (TerminalRateHeckeBudget.cofinal s x t B p T right
    sources.andE₁ sources.andE₂ places hB).andE₁
  have aux : Γ ⊢[PRAAx] zle b.gamma (ZT.ofNat ℓ) := by
    have h := SignedPrimeHeight.rounded (s := P) clear (factorial_positive L) gamma
    change Γ ⊢[PRAAx] zle (ZT.ofNat T*(b.gamma-ZT.ofNat one))
      (ZT.ofNat D*ZT.ofNat (T*z.base)) at h
    apply AlgebraTactics.zt_mul_le_cancel_nat_left ht
    ipra_zle zsl h + 𝔞 T*sl scalar
  have long := TerminalRateHeckeBudget.volume s x t B p T v Δ b.volume
    right sources.andE₁ sources.andE₂ places hB hv (by
      have h := SignedPrimeHeight.rounded (s := P) clear (factorial_positive L) volume
      change Γ ⊢[PRAAx] zle (ZT.ofNat T*(b.volume-ZT.ofNat one))
        (ZT.ofNat D*(ZT.ofNat v*(ZT.ofNat (T*z.base)+ZT.ofNat z.lifts*H))) at h
      ipra_zle zsl h)
  have tail : Γ ⊢[PRAAx] zle (ZT.ofNat a.auxiliary*(b.short+b.gamma))
      (ZT.ofNat (completionCost z.far z.base ℓ r v)) := by
    change Γ ⊢[PRAAx] zle b.short (ZT.ofNat (rankFactor z.far z.base*ℓ)) at short
    unfold completionCost
    ipra_zle 𝔞 a.auxiliary*(zsl short + zsl aux) + 𝔞 ((rankFactor z.far z.base+one)*ℓ)*sl missing
  exact le_chart_cap a N D M L g q ht
    (of_separate (b := b) (u := a.auxiliary) (S := fact z.far) (E := E) (F := fact L) cov long tail)

#print axioms chart_cap_of_heights

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
