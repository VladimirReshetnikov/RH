import IPRADerivations.Algebra.DividedPowers.ClearedCurve
import IPRADerivations.Algebra.FiniteSeries.TaylorDilation

/-! # Taylor substitution and the logarithmic step on a cleared curve -/

set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr sequence_congr_bounded sequence_eq_of_entries)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def thetaTaylor (p k F R S d L a b Z : PTm n) :=
  taylorAt readT (pw p k) F R S (wordLength d L) (succ d) Z (clearedCurve p k F R S a b d)
omit [Coefficients] in
ipra_subst thetaTaylor [subst_taylorAt,subst_wordLength,subst_clearedCurve,pw]

theorem theta_taylor_at [ModularCoefficients] (p k F R S d L a b Z H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b)
    (ht : Γ ⊢[PRAAx] taylorEquations (pw p k) F R S a b d H) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] thetaTaylor p k F R S d L a b Z ≐
      taylorAt readT q F R S N (succ d) (jetScale q F N p Z) H := by
  refine (taylor_at_dilation _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_).eqSymm
  ipra_enter [hi] with [hp,hq,hF,hR,hb,ht] using [subst_clearedCurve,subst_prime,
    subst_taylorEquations,subst_coeffScale,pw]
  exact (readT_row (cleared_curve_agreement hp hq hF hR hb ht (Common.le_of_lt_succ hi))).eqSymm

def parameterTaylor (p k F R S d L a b Z : PTm n) :=
  taylorAt readY (pw p k) F R S (wordLength d L) (succ d) Z (clearedCurve p k F R S a b d)
omit [Coefficients] in
ipra_subst parameterTaylor [subst_taylorAt,subst_wordLength,subst_clearedCurve,pw]

theorem parameter_taylor_at [ModularCoefficients] (p k F R S d L a b Z H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b)
    (ht : Γ ⊢[PRAAx] taylorEquations (pw p k) F R S a b d H) :
    let q := pw p k
    let N := wordLength d L
    Γ ⊢[PRAAx] parameterTaylor p k F R S d L a b Z ≐
      taylorAt readY q F R S N (succ d) (jetScale q F N p Z) H := by
  refine (taylor_at_dilation _ _ _ _ _ _ _ _ _ _ _ _ hq hF hR ?_).eqSymm
  ipra_enter [hi] with [hp,hq,hF,hR,hb,ht] using [subst_clearedCurve,subst_prime,
    subst_taylorEquations,subst_coeffScale,pw]
  exact (readY_row (cleared_curve_agreement hp hq hF hR hb ht (Common.le_of_lt_succ hi))).eqSymm

theorem cleared_equations_at {p k F R S a b N H i : PTm n}
    (eqs : Γ ⊢[PRAAx] clearedEquations p k F R S a b N H) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] clearedStep p k F R S a b H i := by
  have steps := eqs.andE₂
  ipra_elim steps at i with [hi] using [subst_clearedStep]

variable [ModularCoefficients]

theorem cleared_log_step (p k F R S a b N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b) (hi : Γ ⊢[PRAAx] lt i N) :
    let q := pw p k
    let H := clearedCurve p k F R S a b N
    Γ ⊢[PRAAx] coeffScale q F (succ i) (inst2 readT (succ i) H) ≐
      coeffScale q F p (coeffScale q F (pred q) (cauchy readT readV q F R S H H i)) := by
  have step := cleared_equations_at (cleared_curve_equations p k F R S a b N hp hq hF hR hb) hi
  exact step.eqSymm.sndE.sndE.eqSymm.eqTrans ((Prf.eqRefl _).sndE.sndE)

theorem cleared_log_scalar (p k F R S a b N i : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b) (hi : Γ ⊢[PRAAx] lt i N) :
    let q := pw p k
    let H := clearedCurve p k F R S a b N
    Γ ⊢[PRAAx] coeffScale q F (succ i) (inst2 readT (succ i) H) ≐
      coeffScale q F (p * pred q) (cauchy readT readV q F R S H H i) :=
  (cleared_log_step _ _ _ _ _ _ _ _ _ hp hq hF hR hb hi).eqTrans
    (scale_mul _ _ _ _ _ (le_trans Common.one_le_two hq))

#print axioms theta_taylor_at
#print axioms parameter_taylor_at
#print axioms cleared_equations_at
#print axioms cleared_log_step
#print axioms cleared_log_scalar

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
