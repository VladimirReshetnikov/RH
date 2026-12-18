import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmEnclosures
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexSignedRadii

/-! # Two rational radii with automatically strict rate bounds

The selected squared covolume and the auxiliary squared length may
use independent fractions. Their logarithms are rounded at the same
scale as the two scalar corrections. -/

set_option autoImplicit false
set_option maxHeartbeats 730000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis.RationalLogarithmRate
  (rounded strict_raised under_refined)
open TerminalGeneratorMargin (strict)
open TerminalGramProducer (ratio)
open TerminalLatticeSample (signedQuote)
open TerminalRateBudget (scale target)
open TerminalRateExactFees (Arch)

structure Radii where
  selectedNum : PTm 1
  selectedDen : PTm 1
  shortNum : PTm 1
  shortDen : PTm 1

namespace Radii

variable {Γ : List (Fm PTm 1)} (b : Radii) (K k : PTm 1) {D : PTm 1}

def positive :=
  le one b.selectedNum ⋏ le one b.selectedDen ⋏ le one b.shortNum ⋏ le one b.shortDen

def selected := ratio b.selectedNum b.selectedDen
def short := ratio b.shortNum b.shortDen

def install (a : Arch) (D : PTm 1) :=
  { a with covolume := rounded b.selectedNum b.selectedDen K D
           short := rounded b.shortNum b.shortDen K D }

private theorem strict_rate {x y : PTm 1} (hx : Γ ⊢[PRAAx] le one x)
    (hy : Γ ⊢[PRAAx] le one y) (hd : Γ ⊢[PRAAx] le one D) :
    let A := scale D k
    let z := target k (rounded x y K D)
    Γ ⊢[PRAAx] strict (ratio x y) (ratio (TerminalRateCeiling.top A z) (TerminalRateCeiling.bottom A z)) := by
  have h := TerminalRateBudget.scale_positive D k hd
  exact strict_raised h (under_refined K hx hy hd h)

theorem strict_pair (a : Arch) (g v : PTm 1) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] b.positive) :
    let rate := rates (signedQuote (b.install K a D) g v D K) D k
    Γ ⊢[PRAAx] strict b.selected rate.selectedCap ⋏ strict b.short rate.shortCap :=
  .andI (strict_rate K k h.andE₁ h.andE₂.andE₁ hd)
    (strict_rate K k h.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₂ hd)

#print axioms strict_pair

end Radii

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
