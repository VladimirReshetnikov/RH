import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedGramRates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartEstimate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantChartHeights

/-! # The ordinary chart test for a powered corrected Gram norm

Two numerator units in the selected covolume pay for all four
observation rates and the final exponential ceiling. Evaluate both
signed heights at the principal price of the actual powered norm.
-/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Products (fact)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderAdmissibleRanks (auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalLogarithmRate (logBound under under_weaken)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (numeratorOf denominatorOf)
open SignedPrimeHeight (bound)
open TerminalCorrectedProducer (Input)
open TerminalEmbeddingSource (fees)
open TerminalGainCofinalSource (data)
open TerminalLocalHeight (Budget)
open TerminalLongFormBudget (rankFactor)
open TerminalRateAccount (initial rates)
open TerminalRateBudget (padded)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateDirection (amount)
open TerminalRateExactFees (Arch)
open TerminalRateHeckeBudget (budget lift volumeRow)
open TerminalSourceCredit (count)

variable {Γ : List (Fm PTm 1)}

private theorem reserve (h u : PTm 1) (b : Arch) (cap : ZT 1)
    (hh : Γ ⊢[PRAAx] le one h)
    (paid : Γ ⊢[PRAAx] zle (b.covolume+ZT.ofNat two+ZT.ofNat u*(b.short+b.gamma)+b.volume) cap) :
    Γ ⊢[PRAAx] zle (ZT.ofNat h*(padded (initial b)).arch u) (ZT.ofNat h*cap-ZT.ofNat one) := by
  ipra_zle [Budget.arch,padded,initial] 𝔞 h*zsl paid + sl hh

/-- The rate needed for a rational value. The degree scales the budget,
so several field norms can share a common multiple of their degrees. -/
def chartLogBound (U P e u D : PTm 1) (b : Arch) :=
  logBound U P D (ZT.ofNat (e*P)*(padded (initial b)).arch u)

theorem chart_test_of_log (s : Inputs) (t B I r U : PTm 1) (f : Input) (b : Arch)
    (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (hv : Γ ⊢[PRAAx] le one f.field.columnCount)
    (hm : Γ ⊢[PRAAx] le one f.field.degree) (hp : Γ ⊢[PRAAx] le one f.power) :
    let x := cutoffCoordinate
    let z := data s x t B (TerminalGainArchCofinal.level s x t I)
    let D := denominator s x t B
    let v := f.field.columnCount
    let a := f.chart r
    let h := a.clearing
    let Q := scalarPower U f.power
    let extra := succ (denominatorOf Q)
    let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
    let M := c.mesh
    let L := c.horizon
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact z.far*E*fact L
    let ℓ := TerminalAmountReserve.level s x t B
    let Δ := amount s x t B I M L
    let β := budget D T z.lifts z.rank ℓ
    let H := lift T z.placeCount z.lifts z.base z.far (auxiliaryRank x) z.rank β Δ
    let P := chartScale a z (count z+extra) D E M L
    (Γ ⊢[PRAAx] chartLogBound U f.power f.field.degree a.auxiliary D b) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*fact L)*(b.covolume+ZT.ofNat two))
      (chartGeometry s t B I M L r v).covolume) →
    (Γ ⊢[PRAAx] zle b.short (ZT.ofNat (rankFactor z.far z.base*ℓ))) →
    (Γ ⊢[PRAAx] bound P b.gamma (fees a.gamma one a.degree) (ZT.ofNat (T*z.base))) →
    (Γ ⊢[PRAAx] bound P b.volume (volumeRow a)
      (ZT.ofNat v*(ZT.ofNat (T*z.base)+ZT.ofNat z.lifts*H))) →
    (Γ ⊢[PRAAx] nonzero Q ⋏ chartHeightTest s t B I Q r v a) := by
  intro x z D v a h Q extra c M L E T ℓ Δ β H P log cov short gamma volume
  have hd := (exact_scale s x t B sources.andE₁ sources.andE₂ places hB).andE₁
  have hh : Γ ⊢[PRAAx] le one h := Common.one_le_mul _ _ hm hp
  have paid := chart_cap_of_heights s t B I M L (count z+extra) r v a
    {b with covolume := b.covolume+ZT.ofNat two} right sources places hB hv hh
    (le_refl (monus v r)) cov short gamma volume
  let cap := principalChartCap s t B I Q r v a
  have rate : Γ ⊢[PRAAx] under (zabs (numeratorOf Q)) (denominatorOf Q) D
      (ZT.ofNat h*cap-ZT.ofNat one) :=
    under_weaken hd log (reserve h a.auxiliary b cap hh paid)
  exact .andI rate.andE₁.andE₁ (TerminalRateCeiling.fits _ _ _ _ hd rate)

theorem chart_test_of_norms (s : Inputs) (t B I r : PTm 1) (f : Input) (b : Arch)
    (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) cutoffCoordinate)
    (hB : Γ ⊢[PRAAx] le one B) (hv : Γ ⊢[PRAAx] le one f.field.columnCount)
    (hm : Γ ⊢[PRAAx] le one f.field.degree) (hp : Γ ⊢[PRAAx] le one f.power)
    (nz : Γ ⊢[PRAAx] nonzero (f.field.q r)) :
    let x := cutoffCoordinate
    let z := data s x t B (TerminalGainArchCofinal.level s x t I)
    let D := denominator s x t B
    let v := f.field.columnCount
    let a := f.chart r
    let h := a.clearing
    let Q := scalarPower (f.field.q r) f.power
    let extra := succ (denominatorOf Q)
    let c := principalPrice s t B I (valuationClearing z h) h r (valuationRow z Q h r) extra
    let M := c.mesh
    let L := c.horizon
    let E := levelPower (fullCount s.leftModulus x)
    let T := fact z.far*E*fact L
    let ℓ := TerminalAmountReserve.level s x t B
    let Δ := amount s x t B I M L
    let β := budget D T z.lifts z.rank ℓ
    let H := lift T z.placeCount z.lifts z.base z.far (auxiliaryRank x) z.rank β Δ
    let P := chartScale a z (count z+extra) D E M L
    (Γ ⊢[PRAAx] f.field.norms r (rates b D v)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (E*fact L)*(b.covolume+ZT.ofNat two))
      (chartGeometry s t B I M L r v).covolume) →
    (Γ ⊢[PRAAx] zle b.short (ZT.ofNat (rankFactor z.far z.base*ℓ))) →
    (Γ ⊢[PRAAx] bound P b.gamma (fees a.gamma one a.degree) (ZT.ofNat (T*z.base))) →
    (Γ ⊢[PRAAx] bound P b.volume (volumeRow a)
      (ZT.ofNat v*(ZT.ofNat (T*z.base)+ZT.ofNat z.lifts*H))) →
    (Γ ⊢[PRAAx] nonzero Q ⋏ chartHeightTest s t B I Q r v a) := by
  intro x z D v a h Q extra c M L E T ℓ Δ β H P norms cov short gamma volume
  have hd := (exact_scale s x t B sources.andE₁ sources.andE₂ places hB).andE₁
  exact chart_test_of_log s t B I r (f.field.q r) f b right sources places hB hv hm hp
    (f.field.log_of_norms r f.power D b hm hd nz norms) cov short gamma volume

#print axioms chart_test_of_log
#print axioms chart_test_of_norms

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
