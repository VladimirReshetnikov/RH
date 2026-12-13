import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleJoin

/-! Use the positive chosen rank and one coordinate minor to recover
the positive row, class and coordinate counts. The two matrix estimates
and two multiplier estimates need no separate bound on the filling
when that bound is already supplied by a diagram search. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open GaussianRationalRankRowBound (rank_le_rows)
open TerminalGeneratorFilling (filling)
open TerminalGeneratorMargin (strict)
open TerminalGramProducer (Rates)
open TerminalReferenceGram (coordinates coordinate_shape rank_of_minor)

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)

theorem minor_counts (u i W : PTm 1)
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le r a.columns)
    (minor : Γ ⊢[PRAAx] coordinateMinor a L r u i W) :
    Γ ⊢[PRAAx] le one a.coordinates ⋏ le one a.classes := by
  let X := coordinates (originalCoordinates a L r u i) a.classes a.coordinates a.columns
  have full := rank_of_minor _ _ _ _ (coordinate_shape _ _ _ _) minor.andE₁ minor.andE₂
  have rows := le_congr full (.eqRefl _) (rank_le_rows X (a.coordinates*a.classes) a.columns)
  have h := le_trans (le_trans hr hk) rows
  exact .andI (OrderTactics.one_le_of_mul_left h) (OrderTactics.one_le_of_mul_right h)

def sampleCaps (u : PTm 1) :=
  let d := compile a L r u
  strict b.selected z.selectedCap ⋏ strict b.short z.shortCap ⋏
  side r b d d.conjugate ⋏ side r b d d.original ⋏
  scalar d.gamma a.degree b.gammaNum b.gammaDen z.gammaNum z.gammaDen ⋏
  scalar d.volume a.degree b.volumeNum b.volumeDen z.volumeNum z.volumeDen

theorem frame_of_filling (E V u i W : PTm 1)
    (hr : Γ ⊢[PRAAx] le one r) (hk : Γ ⊢[PRAAx] le r a.columns)
    (hx : Γ ⊢[PRAAx] le one a.support) (hz : Γ ⊢[PRAAx] z.positive)
    (f : Γ ⊢[PRAAx] le a.coordinates a.rows ⋏
      filling a.filling a.rows a.coordinates b.filling ⋏ injectiveFilling a)
    (caps : Γ ⊢[PRAAx] sampleCaps a L r z b u)
    (hu : Γ ⊢[PRAAx] le (advanceGrid a L b.filling (filledLoss a b E) V) u)
    (hi : Γ ⊢[PRAAx] lt i a.degree)
    (minor : Γ ⊢[PRAAx] coordinateMinor a L r u i W)
    (hV : Γ ⊢[PRAAx] le (heightAt a L r (referenceAt a L r u i)) V)
    (p : Γ ⊢[PRAAx] rawComparison a L r b E V u i) :
    Γ ⊢[PRAAx] dimensions a r z ⋏ estimates a L r z b u ⋏
      frameChecks a L r b (filledLoss a b E) V u i := by
  have h := minor_counts a L r u i W hr hk minor
  have d : Γ ⊢[PRAAx] dimensions a r z :=
    .andI (le_trans h.andE₁ f.andE₁) (.andI h.andE₂ (.andI hx (.andI hk hz)))
  have e : Γ ⊢[PRAAx] estimates a L r z b u := .andI f.andE₂.andE₁ caps
  exact .andI d (.andI e (checks_of_coordinates a L r b E V u i z W d e hu hi
    h.andE₁ f.andE₂.andE₂ minor hV p))

#print axioms minor_counts
#print axioms frame_of_filling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
