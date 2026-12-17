import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPascalEvaluation

/-! # Alternating Pascal rows evaluate to powers of the cyclic difference -/

set_option autoImplicit false
set_option maxHeartbeats 580000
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

def row (q : ℕ) : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => step q 0 (row q k)

theorem row_bound (hq : 1 ≤ q) (k : ℕ) : ∀ c ∈ row q k, c ≤ q := by
  induction k with
  | zero => simpa [row] using hq
  | succ k ih => exact step_bound _ (Nat.zero_le q) ih

theorem eval_one (U h : PTm n) : Γ ⊢[PRAAx] matEq (eval U h [1]) (identityMat h) h h := by
  have e := matEq_trans (matAdd_congr_matEq (scale_zero (Γ := Γ) (identityMat h) h h)
    (matEq_refl (identityMat h) h h)) (matAdd_zero_left _ _ _)
  exact matEq_trans (eval_head _ _ _) (matEq_trans (matEq_symm (scale_succ zero _ _ _)) e)

theorem eval_next (hp : Γ ⊢[PRAAx] prime (num q)) (u : Γ ⊢[PRAAx] integralRect (num q) U h h)
    (cs : List ℕ) (ok : ∀ c ∈ cs, c ≤ q) :
    Γ ⊢[PRAAx] sameMod (num q) (eval U h (step q 0 cs))
      (matMul (δ U h) (eval U h cs) h h h) h h := by
  have hd : Γ ⊢[PRAAx] matEq (eval U h (0 :: cs)) (matMul U (eval U h cs) h h h) h h :=
    matEq_trans (matAdd_congr_matEq (scale_zero _ _ _) (matEq_refl _ _ _)) (matAdd_zero_left _ _ _)
  have e := same_sub_of_add hp (eval_step hp u cs (Nat.zero_le q) ok)
  exact same_trans hp e (same_of_equal hp (matEq_trans
    (RationalMatrixTraceAndProjectors.matSub_congr_matEq (matEq_refl _ _ _) hd)
    (matEq_symm (diff_apply _ _ _ _))))

theorem eval_power (hq : 1 ≤ q) (hp : Γ ⊢[PRAAx] prime (num q))
    (u : Γ ⊢[PRAAx] integralRect (num q) U h h) (k : ℕ) :
    Γ ⊢[PRAAx] sameMod (num q) (eval U h (row q k)) (power (δ U h) h (num k)) h h := by
  induction k with
  | zero =>
    change Γ ⊢[PRAAx] sameMod (num q) (eval U h [1]) (power (δ U h) h zero) h h
    ipra_rw [power_zero] using [subst_sameMod]
    exact same_of_equal hp (eval_one _ _)
  | succ k ih =>
    change Γ ⊢[PRAAx] sameMod (num q) (eval U h (step q 0 (row q k)))
      (power (δ U h) h (succ (num k))) h h
    ipra_rw [power_succ] using [subst_sameMod]
    exact same_trans hp (eval_next hp u _ (row_bound hq k))
      (same_left hp (difference_integral _ _ _ hp u) ih)

#print axioms eval_power

end LeanProofs.IPRA.Analysis.RationalPascal
