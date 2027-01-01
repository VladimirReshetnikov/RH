import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedGramBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftAdjusted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftObservedNorms
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetPrice

/-! # From the observed Gram bounds to the fixed determinant chart

The fixed determinant determines the price before any sampling. After
identifying the observed value with that determinant, it suffices to
pay the short-column charge with its actual multiplicity. In particular
a full-rank selection incurs no short-column charge. -/

set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 52000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open RationalPrimeValuation (nonzero)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open RationalSupMetric (denominatorOf)
open TerminalCorrectedPrice (demandAt)
open TerminalCorrectedProducer (Input)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data)
open TerminalGainCopies (copies)
open TerminalJoinNearBound (baseLogDen)
open TerminalLiftCredit (adjusted adjusted_column adjusted_paid)
open TerminalLocalHeight (Budget)
open TerminalRateAccount (initial)
open TerminalRateBudget (rates padded)
open TerminalRateClearing (denominator exact_scale)
open TerminalRateProjectedColumn (auxiliary)
open TerminalRateSchedule (price)
open TerminalSourceCredit (count)
open TerminalTraceOne (selectedBudget)

variable {Γ : List (Fm PTm 1)}

/-- The demand to use with the observation schedule for the powered value Q. -/
def observedDemand (s : Inputs) (t B I Q h r : PTm 1) :=
  let x := cutoffCoordinate
  let z := data s x t B (level s x t I)
  let A := valuationClearing z h
  let R := valuationRow z Q h r
  let J := factor s t*baseLogDen s x t B
  let R' := copies (correction z A r R) (J*h)
  demandAt z R' (rank s t B (clearing z A*h*r)) one (denominator s x t B)
    (count z+succ (denominatorOf Q))

theorem observed_column_price (s : Inputs) (t B I demand N : PTm 1)
    (left : s.leftModulus = num 18480)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate)) :
    let x := cutoffCoordinate
    let fee := price s x t B (level s x t I) I demand N
    let p := adjusted s x t B I fee.mesh fee.horizon
    Γ ⊢[PRAAx] le one p.H ⋏ columnPrice s t B I fee.mesh fee.horizon p.rate := by
  intro x fee p
  have six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus := by
    rw [left]
    exact dvd_of_eq' (w := num 3080) (Common.succ_pos (num 5)) (by ipra_ring)
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have clocks := TerminalRateJetPrice.at_price s x t B I demand N left sources large div hB bounds
  have mesh := TerminalGainArchSharedClock.paid s x t I (succ demand) N
    sources.andE₁ sources.andE₂ places
  have hm := le_trans (Common.one_le_succ demand) mesh.andE₂.andE₂.andE₁
  have jet := clocks.andE₂.andE₂.andE₂.andE₂
  have paid := adjusted_paid s x t B I fee.mesh fee.horizon zero sources six places hB hm
    jet.andE₂.andE₂.andE₂.andE₁
  exact .andI (exact_scale s x t B sources.andE₁ sources.andE₂ places hB).andE₁
    (adjusted_column s t B I fee.mesh fee.horizon zero sources.andE₁ sources.andE₂ six
      principal hB hm clocks.andE₂.andE₂.andE₁ paid).andE₂

private theorem fit_short (b : Budget) (u : PTm 1) (c a : ZT 1)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat u*b.short) (ZT.ofNat u*a)) :
    Γ ⊢[PRAAx] zle ((padded {b with covolume := c}).arch u)
      ((padded (initial ⟨c,a,b.gammaArch,b.volumeArch⟩)).arch u) := by
  ipra_zle [Budget.arch,padded,initial] zsl h

theorem observed_log (s : Inputs) (t B I M L r P U : PTm 1)
    (g : TerminalCorrectedGram.Data 1) (b : Budget)
    (hm : Γ ⊢[PRAAx] le one g.degree) (nz : Γ ⊢[PRAAx] nonzero U)
    (eq : Γ ⊢[PRAAx] g.q r ≐ U)
    (short : Γ ⊢[PRAAx] zle (ZT.ofNat (g.auxiliary r)*b.short)
      (ZT.ofNat (g.auxiliary r)*auxiliary s t B)) :
    let p := adjusted s cutoffCoordinate t B I M L
    (Γ ⊢[PRAAx] le one p.H) →
    (Γ ⊢[PRAAx] g.norms r (rates (selectedBudget p r b) p.H (g.auxiliary r))) →
    (Γ ⊢[PRAAx] chartLogBound U P g.degree (g.auxiliary r) p.H
      (columnArch s t B r p.rate b.gammaArch b.volumeArch)) := by
  intro p hd norms
  let a := columnArch s t B r p.rate b.gammaArch b.volumeArch
  exact g.log_of_budget_norms r P p.H (g.auxiliary r) U (selectedBudget p r b)
    ((padded (initial a)).arch (g.auxiliary r)) hm hd (le_refl _) nz eq norms
    (fit_short b (g.auxiliary r) a.covolume a.short short)

/-- The chart and all local fees use the fixed field f. The sampled field g
may differ, as long as its dimensions and determinant agree. -/
theorem chart_of_observed (s : Inputs) (t B I r : PTm 1) (f : Input)
    (g : TerminalCorrectedGram.Data 1) (b : Budget)
    (degree : g.degree = f.field.degree) (width : g.columnCount = f.field.columnCount)
    (left : s.leftModulus = num 18480) (right : s.rightModulus = one)
    (sources : Γ ⊢[PRAAx] source s.leftModulus s.twist ⋏ source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) cutoffCoordinate)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (hB : Γ ⊢[PRAAx] le one B) (hr : Γ ⊢[PRAAx] le one r)
    (bounds : Γ ⊢[PRAAx] le one I ⋏ le I (TerminalRateSelected.limit s cutoffCoordinate))
    (hv : Γ ⊢[PRAAx] le one f.field.columnCount)
    (hm : Γ ⊢[PRAAx] le one f.field.degree) (hp : Γ ⊢[PRAAx] le one f.power)
    (nz : Γ ⊢[PRAAx] nonzero (f.field.q r))
    (eq : Γ ⊢[PRAAx] g.q r ≐ f.field.q r)
    (short : Γ ⊢[PRAAx] zle (ZT.ofNat (g.auxiliary r)*b.short)
      (ZT.ofNat (g.auxiliary r)*auxiliary s t B)) :
    let x := cutoffCoordinate
    let z := data s x t B (level s x t I)
    let a := f.chart r
    let Q := scalarPower (f.field.q r) f.power
    let N := count z+succ (denominatorOf Q)
    let demand := observedDemand s t B I Q a.clearing r
    let fee := price s x t B (level s x t I) I demand N
    let p := adjusted s x t B I fee.mesh fee.horizon
    (Γ ⊢[PRAAx] g.norms r (rates (selectedBudget p r b) p.H (g.auxiliary r))) →
    (Γ ⊢[PRAAx] chartFees s t B I f.field.columnCount N fee.mesh fee.horizon a b.gammaArch b.volumeArch) →
    (Γ ⊢[PRAAx] nonzero Q ⋏ chartHeightTest s t B I Q r f.field.columnCount a) := by
  intro x z a Q N demand fee p norms fees
  have paid := observed_column_price s t B I demand N left sources large div hB bounds
  have hg : Γ ⊢[PRAAx] le one g.degree := by rw [degree]; exact hm
  have log := observed_log s t B I fee.mesh fee.horizon r f.power (f.field.q r) g b
    hg nz eq short paid.andE₁ norms
  unfold TerminalCorrectedGram.Data.auxiliary at log
  rw [degree,width] at log
  exact chart_of_column_log s t B I r (f.field.q r) f p.rate b.gammaArch b.volumeArch
    left right sources large div hB hr bounds hv hm hp log paid.andE₂ fees

#print axioms observed_column_price
#print axioms fit_short
#print axioms observed_log
#print axioms chart_of_observed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
