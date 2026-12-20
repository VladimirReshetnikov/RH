import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPrimeValuation

/-! Extract nonzero factors and their signed valuations from a rational product identity. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.Analysis.RationalPrimeFactors

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalPrimeValuation (value nonzero congr_value value_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factors (x y : PTm n) (h : Γ ⊢[PRAAx] nonzero (multiply x y)) :
    Γ ⊢[PRAAx] nonzero x ⋏ nonzero y :=
  (RationalPrimeValuation.nonzero_mul_iff x y).iffMp h

theorem values (p X Y U : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hn : Γ ⊢[PRAAx] nonzero X)
    (e : Γ ⊢[PRAAx] rationalEq X (multiply Y U)) :
    Γ ⊢[PRAAx] nonzero Y ⋏ nonzero U ⋏ ZT.eq (value p X) (value p Y + value p U) := by
  have prod := congr_value p (multiply Y U) X hp hn e.eqSymm
  have nz := factors _ _ prod.andE₁
  have val := value_multiply p Y U hp nz.andE₁ nz.andE₂
  exact .andI nz.andE₁ (.andI nz.andE₂ (ZT.derive
    ((ZT.toZ_eq prod.andE₂).symm.trans (ZT.toZ_eq val.andE₂))))

#print axioms factors
#print axioms values

end LeanProofs.IPRA.Analysis.RationalPrimeFactors
