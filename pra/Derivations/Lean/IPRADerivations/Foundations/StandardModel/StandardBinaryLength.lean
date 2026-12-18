import IPRADerivations.Foundations.StrictBinaryLength
import IPRADerivations.Analysis.RationalArithmetic.StandardModel.StandardGaussianFiniteFolds
import Mathlib.Data.Nat.Log

/-! # Standard values of the two binary searches -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.StrictBinaryLength

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.RiemannIPRA (termValue naturalTerms naturalTerms_sound)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardArithmetic
  (eval_add eval_monus eval_succ eval_zero eval_two eval_pw holds_le holds_lt)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.StandardGaussianFiniteFolds (eval_numeral)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open scoped Fm

variable {n : ℕ}

private theorem read_binaryLength_success (x : PTm n) (e : Fin n → ℕ) :
    termValue x e ≤ 2^termValue (binaryLength x) e := by
  have h := naturalTerms_sound
    (Prf.andE₁ (binary_length_correct (Γ := ([] : List (Fm PTm n))) x)) e (by simp)
  simpa only [holds_le,eval_pw,eval_two] using h

private theorem read_binaryLength_minimal (x : PTm n) (e : Fin n → ℕ)
    {i : ℕ} (hi : i < termValue (binaryLength x) e) :
    ¬ termValue x e ≤ 2^i := by
  let u : PTm n := num i
  have hu : naturalTerms.Holds (lt u (binaryLength x)) e := by
    rw [holds_lt,show termValue u e = i from eval_numeral i e]
    exact hi
  have proof : [lt u (binaryLength x)] ⊢[PRAAx] neg (le x (pw two u)) :=
    binary_length_minimal x u Prf.hyp0
  have h := naturalTerms_sound proof e (by simpa using hu)
  change (naturalTerms.Holds (le x (pw two u)) e → False) at h
  rwa [holds_le,eval_pw,eval_two,show termValue u e = i from eval_numeral i e] at h

/-- The bounded binary search reads back the ceiling of the base-two logarithm. -/
theorem read_binaryLength (x : PTm n) (e : Fin n → ℕ) :
    termValue (binaryLength x) e = Nat.clog 2 (termValue x e) := by
  have htwo : 1 < (2 : ℕ) := by decide
  apply Nat.le_antisymm
  · by_contra! h
    exact read_binaryLength_minimal x e h (Nat.le_pow_clog htwo _)
  · exact (Nat.clog_le_iff_le_pow htwo).2 (read_binaryLength_success x e)

/-- Exact readback of the bounded binary search at every natural input. -/
theorem read_strictBinaryLength (x : PTm n) (e : Fin n → ℕ) :
    termValue (strictBinaryLength x) e = (Nat.log 2 (termValue x e)).succ := by
  unfold strictBinaryLength
  rw [read_binaryLength,eval_add,eval_two,eval_monus,eval_succ,eval_zero]
  let a := termValue x e
  change Nat.clog 2 (2+(a-1)) = (Nat.log 2 a).succ
  have htwo : 1 < (2 : ℕ) := by decide
  by_cases ha : a = 0
  · rw [ha,Nat.log_zero_right]
    simpa using (Nat.clog_pow 2 1 htwo)
  · have hshape : 2+(a-1) = a+1 := by omega
    rw [hshape]
    apply Nat.le_antisymm
    · exact (Nat.clog_le_iff_le_pow htwo).2 (Nat.lt_pow_succ_log_self htwo a)
    · exact (Nat.log_lt_iff_lt_pow htwo ha).2 (Nat.le_pow_clog htwo (a+1))

#print axioms read_binaryLength
#print axioms read_strictBinaryLength

end LeanProofs.IPRA.Foundations.StrictBinaryLength
