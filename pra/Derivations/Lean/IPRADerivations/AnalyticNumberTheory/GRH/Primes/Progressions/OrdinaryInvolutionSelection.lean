import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedMellinVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRetainedSelection

/-! The bounded prime search at level 18480 succeeds on the full
augmented report. Its precision is fixed before the candidate and
the vertex are chosen. No row estimates are assumed here. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionSelection

open_ipra
open OneSidedReportScaleTerms (reportJT reportLT)
open OrdinaryInvolutionClassReport (determinant_guards)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionTowerContour (Chart chart chart_length at_high_stage_selected)
open PrimeRemainderCenterName (source)
open RHContourTowerContext (context)
open RHContourTowerCount (minimumLength)
open TwistThetaRetainedMellinVertex (vertex)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Every column on the report net passes for the same chosen prime. -/
theorem select (c : Chart n) (hT : Γ ⊢[PRAAx] le one c.T) :
    Γ ⊢[PRAAx] c.r.selected :=
  OrdinaryInvolutionRetainedSelection.select vertex c hT

theorem guards (c : Chart n) (hT : Γ ⊢[PRAAx] le one c.T) :
    Γ ⊢[PRAAx] source modulus c.d ⋏ dvd (num 18480) modulus ⋏ dvd modulus (two*(c.d+one)) :=
  determinant_guards c.d c.r.data (select c hT).andE₂.andE₁

theorem selected_at_high_stage (N y L : PTm n) (k : PTm (n+1)) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    context Γ N y L ⊢[PRAAx] (chart N y L k).r.selected :=
  select (chart N y L k) (chart_length N y L k hN)

/-- The high-stage context supplies the positive principal count.
The selected twist has zero count on the same marked rectangle. -/
theorem facts (N y L : PTm n) (k : PTm (n+1))
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hy : Γ ⊢[PRAAx] le (num 100) y)
    (hL : Γ ⊢[PRAAx] le (minimumLength (reportJT one y) (num 16*reportLT N)) L)
    (late : context Γ N y L ⊢[PRAAx] le (chart N y L k).r.split k) :
    context Γ N y L ⊢[PRAAx] (chart N y L k).facts :=
  at_high_stage_selected N y L k hN hy hL late (selected_at_high_stage N y L k hN)

#print axioms select
#print axioms guards
#print axioms selected_at_high_stage
#print axioms facts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionSelection
