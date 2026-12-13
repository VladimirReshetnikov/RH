import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryEventualRequest

/-! Transfer the eventual estimate for one parameter choice to any fixed schedule on the same input. The two lower bounds on the starting exponent pay the cofinal and eventual guards separately. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianExponentialReference (unit_monotone)
open SignedGammaWindowSelection.Grid (scalarAt)
open RHContourTailGrid (x)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule.Request (movingOrder)

variable {Γ : List (Fm PTm 1)}

private theorem coordinates (s : Parameters) (N y : PTm 1) :
    (s.actual N y).N = N ∧ (s.actual N y).y = y := ⟨rfl,rfl⟩

theorem eventual_transfer (a s : Parameters) (N y j : PTm 1) (k : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hj : Γ ⊢[PRAAx] le (Path.tailIndex N y) j)
    (hk : Γ ⊢[PRAAx] le (scalarAt k x) (unit j)) :
    let b := a.actual N y
    ([b.cofinalGuard b.tailOrder, le (scalarAt k (sndT (var 0))) cutoffCoordinate] ⊢[PRAAx]
      TerminalContext.nearRow b.movingInputs (movingOrder b.tailOrder)) →
    (Γ ⊢[PRAAx] s.integers N y j) := by
  intro b near
  let r := s.actual N y
  let L := r.initialLength s.W s.D s.c (s.level N y)
  have f := coordinates a N y
  have h := coordinates s N y
  have hn : Γ ⊢[PRAAx] le (num 100) b.N := hN
  have step := unit_monotone hj
  have floor := le_trans (a.tail_floor (Γ := Γ) N y).andE₁ step
  have power := le_trans (s.tail_floor (Γ := Γ) N y).andE₂ step
  have mesh := (s.fixed_budget (Γ := Γ) N y).andE₂.andE₂
  exact eventual_request b r (s.stage N y) (s.precision N y) j L k
    (h.1.trans f.1.symm) (h.2.trans f.2.symm) hn floor hk near
    (s.center_data N y hN) mesh power

#print axioms eventual_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
