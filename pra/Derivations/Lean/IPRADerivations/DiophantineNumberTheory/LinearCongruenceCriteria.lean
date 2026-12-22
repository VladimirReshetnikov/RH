import IPRADerivations.DiophantineNumberTheory.LinearCongruenceVector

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

ipra_subst vectorDivisible [dvd, rem, ↓Gcd.subst_gcd, subst_entry, Syn.subst_shift, Syn.shift_subst]

theorem vector_divisible_at {q D c B i : PTm n}
    (div : Γ ⊢[PRAAx] vectorDivisible q D c B) (hi : Γ ⊢[PRAAx] lt i D) :
    Γ ⊢[PRAAx] dvd (gcd c q) (entry B i) := by
  ipra_elim div at i with [hi] using [dvd, rem, ↓Gcd.subst_gcd, subst_entry]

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
