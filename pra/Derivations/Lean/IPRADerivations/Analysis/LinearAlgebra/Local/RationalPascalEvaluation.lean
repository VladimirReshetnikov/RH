import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdditiveCongruence

/-! # A checked coefficient step for multiplying a matrix polynomial by I − U -/

set_option autoImplicit false
set_option maxHeartbeats 380000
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

/-- Coefficients are in ascending order. Only the list length and coefficients
are fixed outside iPRA. The matrix, dimension and all congruences are internal. -/
def eval (U h : PTm n) : List ℕ → PTm n
  | [] => zeroMat h h
  | c :: cs => matAdd (scalarId h c) (matMul U (eval U h cs) h h h) h h

def digit (q a b : ℕ) := if b ≤ a then a - b else a + q - b

def step (q : ℕ) : ℕ → List ℕ → List ℕ
  | b, [] => [digit q 0 b]
  | b, a :: xs => digit q a b :: step q a xs

theorem digit_add (a : ℕ) (hb : b ≤ q) :
    digit q a b + b = a ∨ digit q a b + b = q + a := by
  unfold digit
  split <;> omega

theorem digit_bound (ha : a ≤ q) (hb : b ≤ q) : digit q a b ≤ q := by
  unfold digit
  split <;> omega

theorem step_bound (cs : List ℕ) (hb : b ≤ q) (ok : ∀ c ∈ cs, c ≤ q) :
    ∀ c ∈ step q b cs, c ≤ q := by
  induction cs generalizing b with
  | nil => simpa [step] using digit_bound (Nat.zero_le q) hb
  | cons a cs ih =>
    simp only [List.forall_mem_cons] at ok
    simp only [step, List.forall_mem_cons]
    exact ⟨digit_bound ok.1 hb, ih ok.1 ok.2⟩

theorem eval_head (U h : PTm n) (a : ℕ) :
    Γ ⊢[PRAAx] matEq (eval U h [a]) (scalarId h a) h h :=
  matEq_trans (matAdd_congr_matEq (matEq_refl (scalarId h a) h h) (matMul_zero_right h h h U))
    (matAdd_zero_right _ _ _)

theorem eval_step (hp : Γ ⊢[PRAAx] prime (num q)) (u : Γ ⊢[PRAAx] integralRect (num q) U h h)
    (cs : List ℕ) (hb : b ≤ q) (ok : ∀ c ∈ cs, c ≤ q) :
    Γ ⊢[PRAAx] sameMod (num q) (matAdd (eval U h (step q b cs)) (eval U h (b :: cs)) h h)
      (eval U h cs) h h := by
  induction cs generalizing b with
  | nil =>
    have x := eval_head (Γ := Γ) U h (digit q 0 b)
    have y := eval_head (Γ := Γ) U h b
    have z := scale_zero (Γ := Γ) (identityMat h) h h
    exact same_trans hp (same_of_equal hp (matAdd_congr_matEq x y))
      (same_trans hp (scalarId_reduce h hp (digit_add 0 hb)) (same_of_equal hp z))
  | cons a cs ih =>
    simp only [List.forall_mem_cons] at ok
    let Y := eval U h (step q a cs)
    let Z := eval U h (a :: cs)
    have tail := same_left hp u (ih ok.1 ok.2)
    have swap := exchange (Γ := Γ) (scalarId h (digit q a b)) (matMul U Y h h h)
      (scalarId h b) (matMul U Z h h h) h h
    have combine := matEq_symm (matMul_add_right (Γ := Γ) U Y Z h h h)
    have digits := scalarId_reduce h hp (digit_add a hb)
    have sum := same_add hp digits (same_of_equal hp combine)
    have carry := same_add hp (same_of_equal hp (matEq_refl (scalarId h a) h h)) tail
    exact same_trans hp (same_of_equal hp swap) (same_trans hp sum carry)

#print axioms step_bound
#print axioms eval_step

end LeanProofs.IPRA.Analysis.RationalPascal
