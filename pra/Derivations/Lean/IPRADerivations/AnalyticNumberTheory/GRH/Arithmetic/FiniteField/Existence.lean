import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.AnnihilatorLower

/-! Existence of a monic irreducible in every positive degree
over every prime field, as a closed iPRA derivation. The
witness for the original search is the least annihilator
obtained in the cyclic quotient by X^(p^d−1)−1. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open HeckeColengthIrreducibleSearch
  (firstMonicIrreducibleWord first_monic_irreducible_word_of_witness first_monic_irreducible_word_passes)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d : PTm n}

namespace Annihilator

def witness (p d : PTm n) := lowerWord p (size p d) (monus p one) (start p d)

theorem witness_valid (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] valid p d (witness p d) := by
  have twoP := hp.andE₁
  have u := le_trans Common.one_le_two twoP
  have m := size_positive twoP hd
  have h : Γ ⊢[PRAAx] ring p (size p d) (monus p one) :=
    .andI twoP (.andI m (lt_of_lt_of_le (pred_word_lt u) (le_base_pw m)))
  have fit := size_mono twoP (le_congr (Common.pos_of_one_le hd) (.eqRefl _) (le_refl d))
  have a : Γ ⊢[PRAAx] member p (size p d) (start p d) := sieve_member h fit
  have s := least_spec h hp a
  have f := field h hp a
  have eq := le_antisymm (degree_le s f) (degree_ge hd s f)
  ipra_rw [eq] at f using [subst_valid]
  exact f

end Annihilator

theorem search_succeeds (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] lt (firstMonicIrreducibleWord p d) (pw p d) :=
  let a := (Annihilator.witness_valid hp hd).andE₂.andE₂
  first_monic_irreducible_word_of_witness _ _ _ a.andE₁ a.andE₂

theorem first_valid (hp : Γ ⊢[PRAAx] Primes.prime p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] valid p d (firstMonicIrreducibleWord p d) :=
  let hit := search_succeeds hp hd
  .andI (le_congr (.eqRefl _) (test_of_prime hp).eqSymm (le_refl one))
    (.andI hd (.andI hit (first_monic_irreducible_word_passes _ _ hit)))

def existence : Fm PTm 0 :=
  Fm.all (Fm.all (Primes.prime (var 1) ⟶ le one (var 0) ⟶
    valid (var 1) (var 0) (firstMonicIrreducibleWord (var 1) (var 0))))

theorem existence_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] existence :=
  .allI (.allI (.impI (.impI (first_valid .hyp1 .hyp0))))

#print axioms Annihilator.witness_valid
#print axioms search_succeeds
#print axioms first_valid
#print axioms existence_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
