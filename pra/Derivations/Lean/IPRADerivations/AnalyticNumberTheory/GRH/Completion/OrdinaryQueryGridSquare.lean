import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryGridPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCosetPrice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateCyclicSourceFit

/-! # The square of the grid scale fits the source bound

The group order and grid denominator together use at most b bits per
place. The source degree contains x b boxes for each of these places.
Thus the squared scale fits before the cyclic differences are applied. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 49000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness

open_ipra


open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open SpreadColumnBasis (sourceBase sourceBound sourceDegree)
open TerminalRateCyclicSourceCap (source_fit)

private theorem square_le_source {n : ℕ} {Γ : List (Fm PTm n)} {b f h x k c : PTm n}
    (hx : Γ ⊢[PRAAx] le one x) (hk : Γ ⊢[PRAAx] le one k)
    (hf : Γ ⊢[PRAAx] le one f) (hh : Γ ⊢[PRAAx] le one h)
    (cap : Γ ⊢[PRAAx] le c (pw two (b*f))) :
    Γ ⊢[PRAAx] le (c*c) (sourceBound k f h (x*b)) := by
  have width : Γ ⊢[PRAAx] le two (sourceBase k f h) := by
    have pos := pw_one_le (Common.one_le_mul _ _ hf hk) two
    unfold sourceBase
    ipra_le 4 + 6*sl hh + 𝔞 (num 6*h)*sl pos
  have len : Γ ⊢[PRAAx] le (b*f+b*f) (num 6*sourceDegree k f (x*b)) := by
    unfold sourceDegree
    ipra_le 𝔞 (num 6*k*f+num 4*b*f) + 𝔞 (num 6*b*f)*sl hx
  exact le_trans (Common.mul_le_mul cap cap)
    (le_congr (pw_add two _ _) (.eqRefl _)
      (le_trans (pw_le_pw_exp Common.one_le_two len) (pw_le_pw _ width)))

theorem grid_square (u : GaussianWitness) (q : Request)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N) :
    let c := (querySpan q u.data.projection.span).N * u.gridDivisor q
    [q.supplyGuard q.tailOrder] ⊢[PRAAx] le (c*c) (cosetAllowance q) := by
  intro c
  have src := q.supply_sources q.tailOrder
  have guard : [q.supplyGuard q.tailOrder] ⊢[PRAAx] q.supplyGuard q.tailOrder := Prf.hyp0
  have fit := source_fit q.movingInputs cutoffCoordinate (movingOrder q.tailOrder) one zero
    src.andE₁ src.andE₂ (le_trans (le_add_right _ _) guard.andE₂.andE₂) (le_refl _)
  have grid := u.grid_scale_bounds q hN
  exact square_le_source grid.andE₁ fit.andE₁ fit.andE₂.andE₁ fit.andE₂.andE₂.andE₁
    grid.andE₂.andE₂.andE₂

#print axioms grid_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.GaussianWitness
