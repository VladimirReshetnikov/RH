import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrameReadings

/-! Recover the paired determinant floor from a single labelled
comparison to an independent frame. All solver choices and
both mesh thresholds are computed from this data. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRowElimination (shape)
open TerminalGeneratorFilling (filling)

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r Y K J : PTm 1)

def heightAt := frameCap (fixed a L r) Y

def testAt (u i : PTm 1) := floorTest (fixed a L r)
  (inverseScale (fixed a L r) (heightAt a L r Y)) (solverAt a L r Y K J)
  (solverIndex a L r Y K J u i)

theorem floor_at_label (u i : PTm 1)
    (ha : Γ ⊢[PRAAx] admissible a)
    (hb : Γ ⊢[PRAAx] le one a.rows) (hx : Γ ⊢[PRAAx] le one a.support)
    (hr : Γ ⊢[PRAAx] le r a.columns) (hf : Γ ⊢[PRAAx] filling a.filling a.rows a.coordinates K)
    (hi : Γ ⊢[PRAAx] lt i a.degree) (hu : Γ ⊢[PRAAx] le (frameGrid a L r Y K J) u)
    (s : Γ ⊢[PRAAx] shape Y (a.rows*a.classes) a.columns)
    (indep : Γ ⊢[PRAAx] rank Y (a.rows*a.classes) a.columns ≐ a.columns)
    (p : Γ ⊢[PRAAx] pairFits (compile a L r u) r i Y J (resolutionAt a L r Y K J)) :
    Γ ⊢[PRAAx] testAt a L r Y K J u i := by
  have v := frame_readings a L r Y K J u i ha hb hx hr hf hi hu p
  exact frame_floor (fixed a L r) Y (errorAt a L K J) (capAt a L K J)
    (resolutionAt a L r Y K J) (solverAt a L r Y K J) _ s indep
    (le_add_left _ _) (le_add_left _ _) v.andE₁ v.andE₂

#print axioms floor_at_label

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
