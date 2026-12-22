import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorTrace
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics

/-!
# Processed and remaining factors on the least-prime trace

Every remaining product divides the original denominator. The quotient is
the processed product. The quotient is multiplied by the removed prime at
an active step, and the trace ends with remaining product one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageTrace

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorTrace (trT tr_zero tr_succ trace_prime step_pos step_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (lpf)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans' dvd_self' dvd_of_eq' eq_of_dvd' pos_of_eq_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original denominator divided by the remaining product. -/
abbrev processed (i M : PTm n) := quo M (trT i M)

/-- For a positive starting denominator every remaining product is positive. -/
theorem tail_pos (i M : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ ⊢[PRAAx] trT i M ≐ succ (pred (trT i M)) := by
  ipra_rcases (zero_or_succ i) as base | successor with [hM]
  · ipra_rw [base, tr_zero]
    exact hM
  · ipra_rw [successor, tr_succ]
    exact Common.pos_of_one_le (step_pos (trT (pred i) M))

private theorem divides_step (i M : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (prior : Γ ⊢[PRAAx] dvd (trT i M) M) : Γ ⊢[PRAAx] dvd (trT (succ i) M) M := by
  ipra_rcases (lt_or_le one (trT i M)) as active | stopped with [hM, prior]
  · exact dvd_trans' (tail_pos (succ i) M hM) (tail_pos i M hM)
      (dvd_of_eq' (tail_pos (succ i) M hM) (trace_prime active).andE₂.eqSymm) prior
  · ipra_rw [tr_succ, step_small stopped]
    exact LeanProofs.IPRA.AnalyticNumberTheory.Euler.rem_one M

/-- The remaining product divides the original denominator at every stage. -/
theorem tail_divides (i M : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ ⊢[PRAAx] dvd (trT i M) M := by
  ipra_qfind_at i with (dvd (trT (var 0) (Syn.shift M)) (Syn.shift M)) (by trivial) [dvd, subst_ap2]
  · exact dvd_congr_left (tr_zero M).eqSymm (dvd_self' hM)
  · exact divides_step (var 0) (Syn.shift M) (Common.pos_shift hM).wk Prf.hyp0

/-- The processed and remaining products multiply to the original denominator. -/
theorem stage_factors (i M : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ ⊢[PRAAx] M ≐ processed i M * trT i M :=
  (eq_of_dvd' (tail_pos i M hM) (tail_divides i M hM)).eqTrans (mul_comm _ _)

/-- Every processed product is positive. -/
theorem processed_pos (i M : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ ⊢[PRAAx] processed i M ≐ succ (pred (processed i M)) :=
  pos_of_eq_mul hM ((stage_factors i M hM).eqTrans (mul_comm _ _))

/-- The trace starts with processed product one. -/
theorem processed_zero (M : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ ⊢[PRAAx] processed zero M ≐ one := by
  apply Common.mul_cancel_eq hM
  have f := stage_factors zero M hM
  ipra_rw [tr_zero M] at f
  ipra_lc -natEq f

/-- At an active step the processed product is multiplied by the removed prime. -/
theorem processed_step (i M : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (active : Γ ⊢[PRAAx] le two (trT i M)) :
    Γ ⊢[PRAAx] processed (succ i) M ≐ processed i M * lpf (trT i M) := by
  refine Common.mul_cancel_eq (tail_pos (succ i) M hM) ?_
  have cur := stage_factors i M hM
  ipra_rw [← (trace_prime active).andE₂] at cur
  ipra_lc -natEq (stage_factors (succ i) M hM) + natEq cur

#print axioms tail_divides
#print axioms stage_factors
#print axioms processed_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageTrace
