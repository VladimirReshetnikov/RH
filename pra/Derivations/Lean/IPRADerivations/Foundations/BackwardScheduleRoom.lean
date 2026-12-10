import IPRADerivations.Foundations.BackwardDemand
import IPRADerivations.Core.Division

/-!
# Reusable endpoint / interior room lemma for backward demand schedules

Factors the common interior-vs-endpoint case split (`succ t < T` vs `T ≤ succ t`) used to bound
`quo (horizon D T P (succ t) x) d` from an interior step bound and a final-demand bound.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BackwardScheduleRoom

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open Syn
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm
open LeanProofs.IPRA.Foundations.BackwardDemand

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A bound at an interior demand and at the endpoint gives the bound at the next horizon value. -/
theorem horizon_room_of_step (D : PR 3) (T P x t R d j : PTm n)
    (hd : Γ ⊢[PRAAx] d ≐ succ j)
    (ht : Γ ⊢[PRAAx] lt t T)
    (next : Γ ⊢[PRAAx] le R
      (quo (ap3 D (succ t) (horizon D T P (succ (succ t)) x) x) d))
    (final : Γ ⊢[PRAAx] le (d * R) P) :
    Γ ⊢[PRAAx] le R (quo (horizon D T P (succ t) x) d) := by
  refine .orE (lt_or_le (succ t) T) ?_ ?_
  · have step : (lt (succ t) T :: Γ) ⊢[PRAAx]
        horizon D T P (succ t) x ≐
          ap3 D (succ t) (horizon D T P (succ (succ t)) x) x :=
      horizon_step D T P (succ t) x Prf.hyp0
    exact le_congr (.eqRefl _) (congrAp2 quoF step.eqSymm (.eqRefl _)) next.wk
  · have last : (le T (succ t) :: Γ) ⊢[PRAAx] succ t ≐ T :=
      le_antisymm ht.wk Prf.hyp0
    have atLast : (le T (succ t) :: Γ) ⊢[PRAAx]
        horizon D T P (succ t) x ≐ horizon D T P T x := by
      unfold horizon
      exact backward_index_congr D T P x (congrMonus (.eqRefl T) last)
    have read : (le T (succ t) :: Γ) ⊢[PRAAx]
        horizon D T P (succ t) x ≐ P :=
      atLast.eqTrans (horizon_final D T P x)
    exact le_congr (.eqRefl _) (congrAp2 quoF read.eqSymm (.eqRefl _))
      (Division.le_quo_of_mul_le hd.wk final.wk)

end LeanProofs.IPRA.Foundations.BackwardScheduleRoom
