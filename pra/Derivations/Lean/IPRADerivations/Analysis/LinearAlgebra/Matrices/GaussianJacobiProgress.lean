import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiIteration
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiBound

/-! # Termination of the Gaussian rational Jacobi iteration

Until the search fails, the potential increases by more than 1/Q²
on every iteration. Once no pair remains, later iterations stutter.
The inequality for the actual run is quantifier free. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open LeanProofs.IPRA.Foundations.BoundedPairSearch (limit)
open GaussianMatrixEnergy (total subst_total)
open GaussianRationalMetric (squaredTolerance)
open RationalArgmin (rationalLE rationalEq subst_rationalLE subst_rationalEq eq_le)
open RationalArithmetic (add)
open RationalDivision (positive subtract rationalEq_refl rationalEq_trans)
open RationalScalarRing
open RationalSignedInteger (natCode natCode_congr natCode_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T U V m k Q j a b c : PTm n}

def progress (T U m k Q j : PTm n) :=
  rationalEq (total U m k) (total T m k) ⋏
    (finished U m k Q ⋎ rationalLE (add (potential T m k) (spent j Q)) (potential U m k))

ipra_subst progress [subst_rationalEq,subst_rationalLE,subst_total,subst_finished,
  subst_potential,subst_spent]

theorem progress_transfer (e : Γ ⊢[PRAAx] V ≐ U) (h : Γ ⊢[PRAAx] progress T U m k Q j) :
    Γ ⊢[PRAAx] progress T V m k Q j := by
  ipra_rw [e] using [subst_progress]
  exact h

theorem progress_start (T m k Q : PTm n) : Γ ⊢[PRAAx] progress T T m k Q zero := by
  refine .andI (rationalEq_refl _) (.orI₂ (eq_le (derive ?_)))
  rw [value_add,spent,value_mul,show value Γ (natCode zero) = 0 from value_zero]
  ring

theorem spent_succ (j Q : PTm n) :
    value Γ (spent (succ j) Q) = value Γ (spent j Q) + value Γ (squaredTolerance one Q) := by
  have e : value Γ (natCode (succ j)) = value Γ (natCode j) + 1 :=
    exactEq ((natCode_congr (succ_eq_add_one j)).eqTrans (natCode_add _ _).eqSymm)
  ipra_scalar_norm [spent]
  rw [e]
  ring

theorem increment_spent (h : Γ ⊢[PRAAx] rationalLE (add a (spent j Q)) b)
    (gain : Γ ⊢[PRAAx] positive (subtract c (add b (squaredTolerance one Q)))) :
    Γ ⊢[PRAAx] rationalLE (add a (spent (succ j) Q)) c := by
  have e := (nonnegDiff h).add (pos gain).nonneg
  apply deriveLE
  ipra_scalar_norm at e ⊢
  rw [spent_succ]
  convert e using 1
  ring

theorem progress_step (hq : Γ ⊢[PRAAx] le one Q) (ih : Γ ⊢[PRAAx] progress T U m k Q j) :
    Γ ⊢[PRAAx] progress T (advance U m k Q) m k Q (succ j) := by
  ipra_cases (lt_or_le (pick U m k Q) (limit k k)) as [act,stop] with [hq,ih]
  · have hl := pick_sound act
    have h := rotate_increment hl.andE₁ hl.andE₂.andE₁ hl.andE₂.andE₂.andE₁ hq hl.andE₂.andE₂.andE₂
    refine progress_transfer (advance_active act) (.andI (rationalEq_trans h.andE₁ ih.andE₁) (.orI₂ ?_))
    ipra_cases ih.andE₂ as [bad,live] with [act,h]
    · exact lt_irrefl _ _ (lt_of_lt_of_le act bad)
    · exact increment_spent live h.andE₂
  · exact progress_transfer (advance_finished stop) (.andI ih.andE₁ (.orI₁ stop))

theorem iteration_progress (T m k j : PTm n) (hq : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] progress T (iterate T m k Q j) m k Q j := by
  ipra_induct j (⟨trivial,trivial,trivial⟩) using [subst_progress,subst_iterate]
  · exact progress_transfer (iterate_zero _ _ _ _) (progress_start _ _ _ _)
  · ipra_step [ih] with [hq] using [subst_progress,subst_iterate]
    exact progress_transfer (iterate_succ _ _ _ _ _) (progress_step hq ih)

theorem spent_le_remaining (h : Γ ⊢[PRAAx] rationalEq (total U m k) (total T m k))
    (p : Γ ⊢[PRAAx] rationalLE (add (potential T m k) (spent j Q)) (potential U m k)) :
    Γ ⊢[PRAAx] rationalLE (spent j Q) (remaining T m k) := by
  have b := (nonneg (remaining_nonneg (Γ := Γ) U m k)).add (nonnegDiff p)
  apply deriveLE
  ipra_scalar_norm [remaining,RationalJacobi.sq] at b ⊢
  rw [sound h] at b
  convert b using 1
  ring

theorem finished_of_fuel (hq : Γ ⊢[PRAAx] le one Q) (hj : Γ ⊢[PRAAx] le (fuel T m k Q) j) :
    let U := iterate T m k Q j
    Γ ⊢[PRAAx] rationalEq (total U m k) (total T m k) ⋏ finished U m k Q := by
  have h := iteration_progress T m k j hq
  refine .andI h.andE₁ ?_
  ipra_cases h.andE₂ as [stop,live] with [h,hq,hj]
  · exact stop
  · exact lt_irrefl _ _ (lt_of_lt_of_le (within_fuel hq (spent_le_remaining h.andE₁ live)) hj)

#print axioms subst_progress
#print axioms progress_transfer
#print axioms progress_start
#print axioms spent_succ
#print axioms increment_spent
#print axioms progress_step
#print axioms iteration_progress
#print axioms spent_le_remaining
#print axioms finished_of_fuel

end LeanProofs.IPRA.Analysis.GaussianJacobi
