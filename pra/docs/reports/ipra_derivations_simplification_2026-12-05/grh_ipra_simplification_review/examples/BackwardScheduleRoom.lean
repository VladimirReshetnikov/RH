import IPRADerivations.Foundations.BackwardDemand
import IPRADerivations.Core.Division

/-!
# Candidate reusable endpoint/interior room lemma

REVIEW PROTOTYPE: source-reviewed, not elaborated or kernel-checked in this review.
Pinned source: VladimirReshetnikov/RH, 03f1cb4ca1db4a18a1c9b70b7d5c26127a741011.

This is a proposed factoring of ChartRecentringGuard.stage_room and
SlackScheduleGuard.slack_stage_room. The two schedule-specific arithmetic
proofs remain explicit arguments. It adds no induction or arithmetic axiom.
Compile from a full checkout with the pinned Lean 4.32.0 dependencies built:
  lake env lean /absolute/path/to/BackwardScheduleRoom.lean
-/

set_option autoImplicit false

namespace GRHRefactoringReview

open LeanProofs.ConciseIPRA LeanProofs.IPRA
open Syn
open scoped Fm
open LeanProofs.ConciseIPRA.PTm (zero succ)
open LeanProofs.IPRA.PTm
open LeanProofs.IPRA.Foundations.BackwardDemand

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A bound at an interior demand and at the endpoint gives the bound at
the next horizon value. `next` is a proof in the original context; the
generic proof weakens it only after entering the interior branch. -/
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

#print axioms horizon_room_of_step

end GRHRefactoringReview
