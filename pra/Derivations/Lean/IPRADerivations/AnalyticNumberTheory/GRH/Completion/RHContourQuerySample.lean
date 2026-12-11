import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQueryReady
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinSample

/-! The Taylor part of the error at a bound vertex, with the degree,
logarithm precision and both row budgets taken from the same schedule.
No hypothesis on a polynomial evaluated at a varying grid is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQuerySample

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRootSchedule (binaryLength)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (distanceBounded)
open PrimeRemainderMellinDirichletPrefix (panels)
open QuadraticRightBoxGrid (centeredVertex)
open RHContourEnvelope (size)
open RHContourMellinDomination (weights)
open RHContourMellinExplicit (report)
open RHContourMellinPayment (cost)
open RHContourMellinSample (demand)
open RHContourMellinWindow (polynomial)
open RHContourQuery (fixed atPoint base lift argument)
open RHContourShiftContinuation (degree seedPrecision)
open RHContourShortCosts (weight)
open RHContourShortCutoff (bits)
open RHContourShortGrid (cutoff)
open RHContourShortReady (digits floor)
open RHContourTaylorPayment (scale)
open RHContourWindow (Window)
open SignedGammaWindowSelection.Grid (scalarAt)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem report_at (qF dF bF rF extraF : PTm 1) (μ : PTm 2) (x a j : PTm n)
    (w : Window n) (B C A W y k : PTm n) :
    let g := fixed qF dF bF rF extraF
    let z := atPoint x a j
    let q := scalarAt qF x
    let b := scalarAt bF x
    let r := scalarAt rF x
    let l := bits q b r
    let T := cutoff q b r
    let d := degree w B
    let N := panels g T (base x)
    let Pw := polynomial g d N (base x) k w.C w.E w.K w.κ w.f (chartOrigin w.J)
    (Γ ⊢[PRAAx] le (floor w q A C) B) →
    (Γ ⊢[PRAAx] le one b) →
    (Γ ⊢[PRAAx] le (binaryLength b+r) (A*scale w B)) →
    (Γ ⊢[PRAAx] le (cost (size w.J w.H) l (digits w B C l)) (scalarAt extraF x)) →
    (Γ ⊢[PRAAx] le W (weight C l)) →
    (Γ ⊢[PRAAx] weights g μ N (base x) k w.C w.E w.K w.κ w.f W y) →
    (Γ ⊢[PRAAx] le a (num 3*b)) → (Γ ⊢[PRAAx] le j (two*b)) →
    (Γ ⊢[PRAAx] distanceBounded (evaluate Pw (centeredVertex w.J b one a j))
      (report g g.logClock (argument bF) (lift bF*lift bF) (panels g T z) z k w.C w.E w.K w.κ w.f)
      one (demand w.J w.H w.f (seedPrecision w B))) := by
  intro g z q b r l T d N Pw hc hb ha he hw rows right vert
  have h := RHContourQueryReady.paid qF dF bF rF extraF x a j w B C A W hc hb ha he hw
  exact RHContourQueryPower.report_at qF dF bF rF extraF μ x a j w.J w.H T d l (digits w B C l)
    k w.C w.E w.K w.κ w.f W y (seedPrecision w B) hb right vert h.andE₁ h.andE₂.andE₁ rows
    h.andE₂.andE₂.andE₂

#print axioms report_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQuerySample
