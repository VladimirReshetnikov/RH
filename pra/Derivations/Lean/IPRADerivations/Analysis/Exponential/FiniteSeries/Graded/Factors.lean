import IPRADerivations.Foundations.SequenceDivisibility
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialScalar

/-! At price denominator W, write the root relation as T^(W D) = p.
A coefficient at grade a can supply one missing factor T^(W I) by
giving up a single p when a < W I. Only exact natural quotients
are used, and no division takes place in the residue ring. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_of_dvd')
open Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceDivisibility (multiple multiple_at_entry)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gradedFactor (W I a : PTm n) := monus one (eqb (monus (W*I) a) zero)
def gradedShift (W D I a : PTm n) := monus (a + (W*D) * gradedFactor W I a) (W*I)
def gradedScalar (p W I a z : PTm n) := quo z (pw p (gradedFactor W I a))

ipra_subst gradedFactor
ipra_subst gradedShift
ipra_subst gradedScalar

theorem graded_factor_low (W I a : PTm n) (low : Γ ⊢[PRAAx] lt a (W*I)) :
    Γ ⊢[PRAAx] gradedFactor W I a ≐ one :=
  Common.eqb_compl_one_of_ne (Order.ne_symm (Common.ne_of_lt (Common.one_le_monus_of_lt _ _ low)))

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

def gradedEquations (p W D I a z : PTm n) :=
  (a + (W*D) * gradedFactor W I a ≐ W*I + gradedShift W D I a) ⋏
    z ≐ pw p (gradedFactor W I a) * gradedScalar p W I a z
ipra_subst gradedEquations

theorem graded_at (p F W D I a X l : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le I D)
    (paid : Γ ⊢[PRAAx] multiple p F X ⋎ le (W*I) a) (hl : Γ ⊢[PRAAx] lt l F) :
    Γ ⊢[PRAAx] gradedEquations p W D I a (entry X l) := by
  refine .andI (graded_shift _ _ _ _ hI) (graded_scalar _ _ _ _ _ hp ?_)
  ipra_cases paid as [div,bound] with [hl]
  · exact .orI₁ (multiple_at_entry _ _ _ _ div hl)
  · exact .orI₂ bound

#print axioms graded_at
#print axioms graded_factor_low
#print axioms graded_factor_high
#print axioms graded_shift
#print axioms graded_scalar

end LeanProofs.IPRA.Analysis.GradedExponential
