import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionActualOpening
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsMeshBudget

/-! The selected long grid has enough harmonic precision for the
prime and logarithm comparisons at every integer in its range. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 4200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open NearRowsMeshBudget (fixed)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryRule.Request (x)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

namespace OrdinaryInvolutionQueryRule.Request

theorem long_budget (r : Request) (L : PTm 1)
    (he : Γ ⊢[PRAAx] le (succ L) r.extra) :
    let g := (r.observation L).source
    Γ ⊢[PRAAx] scalarAt g.twist x ≐ r.d ⋏ scalarAt g.modulus x ≐ modulus ⋏
      fixed (scalarAt g.mesh x) (scalarAt g.horizon x) L := by
  intro g
  ipra_rcases r.long_read (Γ := Γ) L as ⟨hd,hq,mesh,extra,clock⟩
  have cover : Γ ⊢[PRAAx] le (scalarAt g.mesh x*unit L) (scalarAt g.horizon x) := by
    refine le_congr (.eqRefl _) (r.long_height L).eqSymm (mul_le_mul_left _ ?_)
    exact le_trans (by ipra_le!) (RationalClosure.succ_le_two_pow _)
  exact .andI hd (.andI hq (NearRowsMeshBudget.paid _ _ L _
    (le_trans (mul_le_mul_left _ (le_trans he extra)) clock) mesh cover))

theorem long_paid (r : Request) (W D c P t F m : PTm 1)
    (he : Γ ⊢[PRAAx] le (r.initialReserve W D c P t F m) r.extra) :
    Γ ⊢[PRAAx] le (succ (r.initialLength W D c P)) r.extra := by
  have enough := NearRowsMeshBudget.clock (Γ := Γ) modulus (r.initialLevel W D c P)
    (r.initialLength W D c P) m (r.realCost t F m)
  exact le_trans enough (le_trans (le_add_left _ _) he)

end OrdinaryInvolutionQueryRule.Request

namespace OrdinaryInvolutionBounded.Parameters

theorem fixed_budget (s : Parameters) (N y : PTm 1) :
    let r := s.actual N y
    let L := r.initialLength s.W s.D s.c (s.level N y)
    let g := (r.observation L).source
    Γ ⊢[PRAAx] scalarAt g.twist x ≐ r.d ⋏ scalarAt g.modulus x ≐ modulus ⋏
      fixed (scalarAt g.mesh x) (scalarAt g.horizon x) L := by
  intro r L g
  let a := basis N y s.A
  let P := s.level N y
  let t := s.stage N y
  let κ := a.centre s.W s.D s.c t s.F s.P₀
  let b := a.start s.W s.D s.c t s.F s.P₀ κ
  have budget := (b.funded (Γ := Γ) s.W s.D s.c P t s.F a.U a.V one).andE₂.andE₂.andE₁
  exact r.long_budget L (r.long_paid s.W s.D s.c P t s.F (s.precision N y) budget)

#print axioms fixed_budget

end OrdinaryInvolutionBounded.Parameters
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
