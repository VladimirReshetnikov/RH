import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySourceColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySampledVolume
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateShortRatio
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateColumnReserve

/-! # Column estimates before choosing the determinant mesh

The short ratio is evaluated at the chosen center and π samples.
For an auxiliary column it is enough to bound the logarithm by
twice the square of the far cutoff times the square of the base.
The level reserve supplies the larger projected allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 42000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra
open LeanProofs.IPRA.Analysis.RationalLogarithmRate (under under_scaled)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open TerminalGainCofinalSource (data geometry placeCount_positive)
open TerminalLongFormBudget (rankFactor)
open TerminalRateClearing (denominator)
open TerminalRateDiagramRows (shortRatio under_short)
open TerminalRateProjectedColumn (auxiliary)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

def auxiliaryRatio (u v : PTm 1) :=
  let z := principalData q q.tailOrder one
  under u v one (ZT.ofNat (rankFactor z.far z.base*z.base))

theorem auxiliary_of_ratio (u v : PTm 1) (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (price : Γ ⊢[PRAAx] auxiliaryRatio q u v) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let B := w.factors.precision q
    Γ ⊢[PRAAx] under u v (denominator s cutoffCoordinate t B) (auxiliary s t B) := by
  intro s t B
  let x := cutoffCoordinate
  let z := data s x t B zero
  let D := denominator s x t B
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x :=
    le_trans (le_add_right _ _) (le_trans (le_add_right _ _) guard.andE₂.andE₂)
  have hb : Γ ⊢[PRAAx] le one B := Common.one_le_succ _
  have hx := le_trans (Common.one_le_succ (num 3))
    (geometry s x t B zero src.andE₁ src.andE₂ large hb).andE₁
  have hf := placeCount_positive s x t B zero src.andE₁.andE₁
  have pos : Γ ⊢[PRAAx] le one (num 100*z.placeCount*x) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ (Common.one_le_succ (num 99)) hf) hx
  have reserve : Γ ⊢[PRAAx] le (D*(num 100*z.placeCount*(x*z.base)))
      (TerminalAmountReserve.level s x t B) :=
    TerminalRateColumnReserve.cofinal s x t B zero (query_right_modulus q) src.andE₁ src.andE₂ large hb
  have paid : Γ ⊢[PRAAx] le (D*z.base) (TerminalAmountReserve.level s x t B) := by
    ipra_le sl reserve + 𝔞 (D*z.base)*sl pos
  change Γ ⊢[PRAAx] under u v one (ZT.ofNat (rankFactor z.far z.base*z.base)) at price
  change Γ ⊢[PRAAx] under u v D (ZT.ofNat (rankFactor z.far z.base*TerminalAmountReserve.level s x t B))
  have hd : Γ ⊢[PRAAx] le one D := (w.gram_scales q guard).andE₁
  refine under_scaled (le_refl one) hd price ?_
  ipra_zle 𝔞 (rankFactor z.far z.base)*sl paid

def columnRatios (i j G a b u v : PTm 1) :=
  let s := q.movingInputs
  shortRatio s cutoffCoordinate (movingOrder q.tailOrder) (fieldDiscriminant s) i j G a b ⋏
    auxiliaryRatio q u v

theorem frame_of_ratios (weights : PTm 2) (L Y p a b u v i j G : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (he : Γ ⊢[PRAAx] le one w.degree) (hv : Γ ⊢[PRAAx] le one w.dimension)
    (frame : Γ ⊢[PRAAx] w.frameBounds q weights L Y p a b u v)
    (clocks : Γ ⊢[PRAAx] sampleClocks q i j G)
    (prices : Γ ⊢[PRAAx] columnRatios q i j G a b u v) :
    Γ ⊢[PRAAx] w.frameInputs q weights L Y p a b u v := by
  let s := q.movingInputs
  let c := w.factors.price q
  have src := (Prf.impI (q.supply_sources q.tailOrder)).ofNil.impE guard
  have inv := w.principal_bounds q hN guard
  have mesh := (w.volume_margins q guard he hv inv.andE₁).andE₂.andE₂.andE₂.andE₁
  dsimp only [sampleClocks] at clocks
  ipra_rcases clocks as ⟨hi,hj,hg⟩
  refine .andI frame (.andI ?_ (w.auxiliary_of_ratio q u v guard prices.andE₂))
  exact under_short s (movingOrder q.tailOrder) (w.factors.precision q) (fieldDiscriminant s)
    c.mesh c.horizon i j G a b src.andE₁ src.andE₂ (modulus_six q)
    (le_trans (le_add_right _ _) guard.andE₂.andE₂) (Common.one_le_succ _) mesh
    inv.andE₂.andE₁ inv.andE₂.andE₂.andE₁ inv.andE₂.andE₂.andE₂.andE₂ hi hj hg prices.andE₁

#print axioms auxiliary_of_ratio
#print axioms frame_of_ratios

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
