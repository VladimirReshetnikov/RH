import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Halving
import IPRADerivations.DiophantineNumberTheory.Coprime

/-! # Halving commutes with reduction between odd moduli -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Multiplication by two is injective on residues modulo an odd integer. -/
theorem cancel_two_mod (p x y : PTm n) (hp : Γ ⊢[PRAAx] le one p) (op : Γ ⊢[PRAAx] rem p two ≐ one)
    (h : Γ ⊢[PRAAx] rem (two * x) p ≐ rem (two * y) p) :
    Γ ⊢[PRAAx] rem x p ≐ rem y p :=
  let _ := hp
  Gcd.rem_mul_cancel_of_coprime (Gcd.coprime_symm (Gcd.coprime_of_rem_one op)) h

theorem half_reduction (p Q : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hQ : Γ ⊢[PRAAx] le one Q)
    (hdiv : Γ ⊢[PRAAx] dvd p Q) (op : Γ ⊢[PRAAx] rem p two ≐ one) (oQ : Γ ⊢[PRAAx] rem Q two ≐ one) :
    Γ ⊢[PRAAx] rem (halfUnit Q) p ≐ rem (halfUnit p) p := by
  apply cancel_two_mod p _ _ hp op
  exact (rem_congr_of_dvd hdiv (twice_half_mod Q hQ oQ)).eqTrans (twice_half_mod p hp op).eqSymm

#print axioms cancel_two_mod
#print axioms half_reduction

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
