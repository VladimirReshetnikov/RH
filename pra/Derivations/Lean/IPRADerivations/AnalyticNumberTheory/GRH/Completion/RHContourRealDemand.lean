import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ScheduleGuardsHorizon
import IPRADerivations.Core.InductTactics
import IPRADerivations.Foundations.PowerTactics

/-! A bound on the actual backward real continuation schedule. Once
the final precision covers the logarithmic cost of the cap, each step
multiplies the current precision by at most 2^24. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealDemand

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BackwardDemand (backward backward_zero backward_succ
  backward_index_congr subst_backward)
open ActualScheduleAssembly (initialDemand)
open ActualScheduleClock (demand demand_at)
open ActualScheduleFamily (stageGrid)
open ChartRecentringGuard (constantCap constant_cap_at lengthSum)
open GaussianCoefficientNameBounds (unit subst_unit)
open MomentCapsSchedule (capLength)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourRealClocks (extra finalCost subst_finalCost)
open ScheduleGuardsHorizon (final_le_backward)
open SlackScheduleProgram (half_degree_closed)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid) (c : PTm 1)

theorem step (t k x : PTm n) (hp : Γ ⊢[PRAAx] le (finalCost g c x) k) :
    Γ ⊢[PRAAx] le (ap3 (demand (constantCap c) (extra g c)) t k x) (unit (num 24)*k) := by
  have read := half_degree_closed (Γ := Γ) (constantCap c) (stageGrid g) (capLength c) t k x
  rw [constant_cap_at] at read
  have exp : Γ ⊢[PRAAx] unit (num 24) ≐ num 16777216 := pw_numeral 2 24
  refine le_congr (demand_at _ _ _ _ _).eqSymm (congrMul exp.eqSymm (.eqRefl k)) ?_
  unfold extra
  ipra_le! with [read,hp] using [finalCost,lengthSum]

private theorem array (T P j x : PTm n) (hp : Γ ⊢[PRAAx] le (finalCost g c x) P) :
    Γ ⊢[PRAAx] le (backward (demand (constantCap c) (extra g c)) T P j x)
      (unit (num 24*j)*P) := by
  ipra_induct j using [subst_unit,subst_backward]
  · ipra_rw [backward_zero]
    unfold unit
    ipra_rw [mul_zero,pw_zero,one_mul]
    exact le_refl _
  · ipra_step [ih] with [hp] using [subst_finalCost]
    ipra_scope i sh Δ shifting [T,P,x]
    let cap := constantCap c
    let H := extra g c
    have lower := final_le_backward (Γ := Δ) cap H T' P' i x'
    have high := step g c (monus T' (succ i)) _ x' (le_trans hp lower)
    have pay := le_trans high (mul_le_mul_left _ ih)
    exact le_congr (backward_succ _ _ _ _ _).eqSymm
      ((mul_assoc _ _ _).eqSymm.eqTrans (congrMul (by ipra_pow_eq using [unit]) (.eqRefl _))) pay

theorem initial (T P x : PTm n) (hp : Γ ⊢[PRAAx] le (finalCost g c x) P) :
    Γ ⊢[PRAAx] le (initialDemand (constantCap c) (extra g c) T P x) (unit (num 24*T)*P) :=
  le_congr (backward_index_congr _ _ _ _ (monus_zero T).eqSymm) (.eqRefl _)
    (array g c T P T x hp)

#print axioms step
#print axioms initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealDemand
