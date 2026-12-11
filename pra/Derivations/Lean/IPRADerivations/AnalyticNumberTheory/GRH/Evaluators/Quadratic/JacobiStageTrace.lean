import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.FactorTrace
import IPRADerivations.Core.BinderTactics

/-!
# Processed and remaining factors on the least-prime trace

Every remaining product divides the original denominator. The quotient is
the processed product. The quotient is multiplied by the removed prime at
an active step, and the trace ends with remaining product one.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageTrace

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.FactorTrace (trT trF tr_zero tr_succ trace_prime step_pos step_small)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (lpf)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_trans' dvd_self' dvd_of_eq' eq_of_dvd' pos_of_eq_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original denominator divided by the remaining product. -/
abbrev processed (i M : PTm n) := quo M (trT i M)

/-- For a positive starting denominator every remaining product is positive. -/
theorem tail_pos (i M : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M)) :
    Γ ⊢[PRAAx] trT i M ≐ succ (pred (trT i M)) := by
  refine .orE (zero_or_succ i) ?_ ?_
  · ipra_branch base with [hM]
    have read := (congrAp2 trF base (.eqRefl M)).eqTrans (tr_zero M)
    exact Common.pos_of_succ (read.eqTrans hM)
  · ipra_branch successor
    have read := (congrAp2 trF successor (.eqRefl M)).eqTrans (tr_succ (pred i) M)
    exact Common.pos_of_succ (read.eqTrans (Common.pos_of_one_le (step_pos (trT (pred i) M))))

private theorem divides_step (i M : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (prior : Γ ⊢[PRAAx] dvd (trT i M) M) : Γ ⊢[PRAAx] dvd (trT (succ i) M) M := by
  refine .orE (lt_or_le one (trT i M)) ?_ ?_
  · ipra_branch active with [hM, prior]
    have factor := (trace_prime active).andE₂.eqSymm
    have current := tail_pos i M hM
    have successor := tail_pos (succ i) M hM
    exact dvd_trans' successor current (dvd_of_eq' successor factor) prior
  · ipra_branch stopped
    have oneTail := (tr_succ i M).eqTrans (step_small stopped)
    exact dvd_congr_left oneTail.eqSymm (LeanProofs.IPRA.AnalyticNumberTheory.Euler.rem_one M)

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
  have factor := (stage_factors zero M hM).eqTrans (congrMul (.eqRefl _) (tr_zero M))
  exact (mul_comm _ _).eqTrans (factor.eqSymm.eqTrans (Common.mul_one_right M).eqSymm)

/-- At an active step the processed product is multiplied by the removed prime. -/
theorem processed_step (i M : PTm n) (hM : Γ ⊢[PRAAx] M ≐ succ (pred M))
    (active : Γ ⊢[PRAAx] le two (trT i M)) :
    Γ ⊢[PRAAx] processed (succ i) M ≐ processed i M * lpf (trT i M) := by
  have factor := (trace_prime active).andE₂
  have current := (stage_factors i M hM).eqTrans (congrMul (.eqRefl _) factor.eqSymm)
  have next := stage_factors (succ i) M hM
  refine Common.mul_cancel_eq (tail_pos (succ i) M hM) ?_
  refine (mul_comm _ _).eqTrans (next.eqSymm.eqTrans (current.eqTrans ?_))
  ipra_ring

#print axioms tail_divides
#print axioms stage_factors
#print axioms processed_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.JacobiStageTrace
