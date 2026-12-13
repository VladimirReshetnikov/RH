import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomialScalar

/-! At price denominator W, write the root relation as T^(W D) = p.
A coefficient at grade a can supply one missing factor T^(W I) by
giving up a single p when a < W I. Only exact natural quotients
are used, and no division takes place in the residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gradedFactor (W I a : PTm n) := monus one (eqb (monus (W*I) a) zero)
def gradedShift (W D I a : PTm n) := monus (a + (W*D) * gradedFactor W I a) (W*I)
def gradedScalar (p W I a z : PTm n) := quo z (pw p (gradedFactor W I a))

ipra_subst gradedFactor
ipra_subst gradedShift
ipra_subst gradedScalar

theorem graded_factor_low (W I a : PTm n) (low : Γ ⊢[PRAAx] lt a (W*I)) :
    Γ ⊢[PRAAx] gradedFactor W I a ≐ one :=
  Common.eqb_compl_one_of_ne (OrderTactics.ne_zero_of_one_le (Common.one_le_monus_of_lt _ _ low))

theorem graded_factor_high (W I a : PTm n) (high : Γ ⊢[PRAAx] le (W*I) a) :
    Γ ⊢[PRAAx] gradedFactor W I a ≐ zero :=
  Common.eqb_compl_zero_of_eq high

theorem graded_shift (W D I a : PTm n) (hI : Γ ⊢[PRAAx] le I D) :
    Γ ⊢[PRAAx] a + (W*D) * gradedFactor W I a ≐ W*I + gradedShift W D I a := by
  apply eq_add_of_le
  ipra_cases (lt_or_le a (W*I)) as [low,high] with [hI]
  · ipra_rw [graded_factor_low W I a low,Common.mul_one_right]
    exact le_trans (mul_le_mul_left W hI) (le_add_left _ _)
  · exact le_trans high (le_add_right _ _)

theorem graded_scalar (p W I a z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (paid : Γ ⊢[PRAAx] dvd p z ⋎ le (W*I) a) :
    Γ ⊢[PRAAx] z ≐ pw p (gradedFactor W I a) * gradedScalar p W I a z := by
  unfold gradedScalar
  ipra_cases (lt_or_le a (W*I)) as [low,high] with [hp,paid]
  · ipra_rw [graded_factor_low W I a low,Common.pw_one]
    apply eq_of_dvd' (ValuationMul.p_pos hp.andE₁)
    ipra_cases paid as [dvd,full] with [low]
    · exact dvd
    · exact le_lt_absurd _ full low
  · ipra_rw [graded_factor_high W I a high,pw_zero,one_mul]
    exact (Division.quo_eq_mul (.eqRefl one) (one_mul z).eqSymm).eqSymm

#print axioms graded_factor_low
#print axioms graded_factor_high
#print axioms graded_shift
#print axioms graded_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
