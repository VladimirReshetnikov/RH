import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.AuxiliaryPrimePower

/-! # Two distinct auxiliary primes in the same progression

Include the first prime in the second exclusion product. Both
selections then avoid E, and the second also avoids the first. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a E : PTm n}

def nextAuxiliaryPrime (p a E : PTm n) := auxiliaryPrime p a (E * auxiliaryPrime p a E)
ipra_subst nextAuxiliaryPrime [subst_auxiliaryPrime]

theorem auxiliary_prime_pair (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le one a)
    (he : Γ ⊢[PRAAx] le one E) :
    let r := auxiliaryPrime p a E
    let s := nextAuxiliaryPrime p a E
    Γ ⊢[PRAAx] (prime r ⋏ neg (dvd r E) ⋏ (rem r (pw p a) ≐ one)) ⋏
      (prime s ⋏ neg (dvd s E) ⋏ (rem s (pw p a) ≐ one)) ⋏ neg (r ≐ s) := by
  intro r s
  have first := auxiliary_prime hp ha he
  have pos : Γ ⊢[PRAAx] le one r := le_trans Common.one_le_two first.andE₁.andE₁
  have second := auxiliary_prime hp ha (Common.one_le_mul E r he pos)
  have off : Γ ⊢[PRAAx] neg (dvd s (E*r)) := second.andE₂.andE₁
  have miss : Γ ⊢[PRAAx] neg (dvd s E) :=
    .impI (off.wk.impE (dvd_mul_all r .hyp0))
  refine .andI first (.andI (.andI second.andE₁ (.andI miss second.andE₂.andE₂)) ?_)
  exact .impI (off.wk.impE (dvd_congr_left .hyp0 (dvd_of_multiple (mul_comm E r))))

#print axioms subst_nextAuxiliaryPrime
#print axioms auxiliary_prime_pair

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
