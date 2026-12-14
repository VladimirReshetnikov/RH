import IPRADerivations.DiophantineNumberTheory.LinearCongruenceVector
import IPRADerivations.Core.LogicTactics

/-! # A divisibility test for a vector of linear congruences

Each coordinate must be divisible by the same gcd. Passing this test
gives a simultaneous solution by the coordinatewise Bézout program. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def vectorDivisible (q D c B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift D) ⟶
    dvd (gcd (Syn.shift c) (Syn.shift q)) (entry (Syn.shift B) (var 0)))

theorem subst_vectorDivisible {m : ℕ} (σ : Fin n → PTm m) (q D c B : PTm n) :
    (vectorDivisible q D c B).subst σ =
      vectorDivisible (Syn.subst σ q) (Syn.subst σ D) (Syn.subst σ c) (Syn.subst σ B) := by
  simp only [vectorDivisible,Fm.subst_all,Fm.subst_imp,subst_lt,dvd,Fm.subst_eq,rem,subst_ap2,
    gcd,subst_ex2,PTm.subst_succ,PTm.subst_zero,subst_entry,Syn.subst_var,Syn.up_zero,Syn.up_succ,
    Syn.subst_shift,Syn.shift_subst]

theorem vector_divisible_at {q D c B i : PTm n}
    (div : Γ ⊢[PRAAx] vectorDivisible q D c B) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] dvd (gcd c q) (entry B i) := by
  have row := Prf.allE i div
  simp only [Fm.subst_imp,subst_lt,dvd,Fm.subst_eq,rem,subst_ap2,gcd,subst_ex2,
    PTm.subst_succ,PTm.subst_zero,subst_entry,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] at row
  exact row.impE hi

theorem solve_vector_entry (q D c B i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hc : Γ ⊢[PRAAx] le one c)
    (hi : Γ ⊢[PRAAx] lt i D) (div : Γ ⊢[PRAAx] vectorDivisible q D c B) :
    Γ ⊢[PRAAx] rem (c * entry (solveVector q D c B) i) q ≐ rem (entry B i) q := by
  ipra_rw [solve_vector_at _ _ _ _ _ hi] using [rem]
  exact solve_of_divisible _ _ _ hq hc (vector_divisible_at div hi)

#print axioms subst_vectorDivisible
#print axioms vector_divisible_at
#print axioms solve_vector_entry

end LeanProofs.IPRA.DiophantineNumberTheory.LinearCongruence
