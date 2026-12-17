import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPascalPower

/-! # Certifying the matrix Frobenius congruence by a finite row of ones -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalPascal

open_ipra exports


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (matAdd matAdd_congr_matEq matAdd_zero_left matAdd_zero_right
  matAdd_assoc matAdd_comm zeroMat matMul_zero_right)
open RationalCyclicAction (exchange power power_integral power_zero power_succ orbitSum orbit_zero
  orbit_succ difference_integral diff_apply)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matAdd_sub_cancel matSub matMul_sub_right)
open RationalLocalExceptional (matMul_add_right)
open RationalNaturalScaling (scale_zero scale_succ)
open RationalMatrixValuation

variable {n : ℕ} {Γ : List (Fm PTm n)} {h U : PTm n} {q a b : ℕ}

local notation "δ" => RationalCyclicAction.difference

open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (orbit_add commute_sum commutes subst_orbitSum subst_power subst_difference)
open RationalBlockTriangular (subst_matAdd)

theorem orbit_one (U h : PTm n) :
    Γ ⊢[PRAAx] matEq (orbitSum U h one) (identityMat h) h h := by
  ipra_rw [orbit_succ,orbit_zero,power_zero] using [subst_matEq,subst_matAdd]
  exact matAdd_zero_left _ _ _

theorem orbit_prepend (U h k : PTm n) :
    Γ ⊢[PRAAx] matEq (orbitSum U h (succ k))
      (matAdd (identityMat h) (matMul U (orbitSum U h k) h h h) h h) h h := by
  have e : Γ ⊢[PRAAx] succ k ≐ one + k := by ipra_ring
  have comm := commute_sum k (show Γ ⊢[PRAAx] commutes U U h from matEq_refl _ _ _)
  ipra_rw [e] using [subst_matEq,subst_orbitSum]
  exact matEq_trans (orbit_add _ _ _ _) (matAdd_congr_matEq (orbit_one _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ (power_one _ _)) (matEq_symm comm)))

theorem eval_ones (U h : PTm n) (k : ℕ) :
    Γ ⊢[PRAAx] matEq (eval U h (List.replicate k 1)) (orbitSum U h (num k)) h h := by
  induction k with
  | zero => exact matEq_symm (matEq_of_eq (orbit_zero _ _))
  | succ k ih =>
    have e := matEq_trans (matEq_symm (eval_head (Γ := Γ) U h 1)) (eval_one _ _)
    rw [List.replicate_succ]
    exact matEq_trans (matAdd_congr_matEq e (matMul_congr_right U h h h ih))
      (matEq_symm (orbit_prepend U h (num k)))

theorem row_test {k : ℕ} (hp : Γ ⊢[PRAAx] prime (num (k+1)))
    (u : Γ ⊢[PRAAx] integralRect (num (k+1)) U h h)
    (check : row (k+1) k = List.replicate (k+1) 1) :
    Γ ⊢[PRAAx] sameMod (num (k+1)) (power (δ U h) h (num (k+1)))
      (δ (power U h (num (k+1))) h) h h := by
  have a := eval_power (Nat.succ_pos _) hp u k
  rw [check] at a
  exact frobenius_from_prefix (m := num k) hp u (.eqRefl _)
    (same_trans hp (reverse_difference hp a) (same_of_equal hp (eval_ones U h (k+1))))

theorem checked_frobenius {k : ℕ} (h : PTm n) (hp : Γ ⊢[PRAAx] prime (num (k+1)))
    (check : row (k+1) k = List.replicate (k+1) 1) :
    Γ ⊢[PRAAx] frobeniusAt (num (k+1)) h := by
  unfold frobeniusAt
  ipra_enter [u] with [hp] using [subst_prime,subst_integralRect,subst_sameMod,subst_power,
    subst_difference,LeanProofs.IPRA.Foundations.NumeralPrimes.subst_num]
  exact row_test hp u check

#print axioms eval_ones
#print axioms checked_frobenius

end LeanProofs.IPRA.Analysis.RationalPascal
