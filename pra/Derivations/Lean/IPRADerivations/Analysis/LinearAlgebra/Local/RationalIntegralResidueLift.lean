import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLevelMultiple
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence

/-! # Integer representatives of local matrix residues

For a p-integral matrix, its common denominator is a unit modulo pᵏ.
Multiply by the denominator and its modular inverse to obtain an
integer matrix with the prescribed residue. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalColumnDenominator (patchQuotient patchQuotient_integer patchFactor
  patchFactor_residue patchFactor_multiple)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat_one)
open RationalPrimeValuationOrder (not_dvd_one_of_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k X m r d : PTm n}

theorem integer_lift_at (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ix : Γ ⊢[PRAAx] integralRect p X m r) :
    let Z := patchQuotient p k one X m r
    Γ ⊢[PRAAx] integerRect Z m r ⋏ modAt p k X Z m r := by
  intro Z
  have res := patchFactor_residue hp hk (not_dvd_one_of_prime hp) ix
  refine .andI (patchQuotient_integer _ _ _ _ _ _) ?_
  refine transAt hp (eqAt hp (matEq_symm (matEq_trans (nat_scale_congr X m r res)
    (scaleMat_one X m r)))) ?_
  exact transAt hp (symmAt hp (reduceAt (patchFactor p k one X m r) k hp ix))
    (eqAt hp (matEq_trans (patchFactor_multiple p k one X m r) (scaleMat_one Z m r)))

theorem integer_lift (hp : Γ ⊢[PRAAx] prime p) (ix : Γ ⊢[PRAAx] integralRect p X d one) :
    ∃ Z : PTm n, Γ ⊢[PRAAx] integerRect Z d one ⋏ modAt p one X Z d one :=
  ⟨patchQuotient p one one X d one, integer_lift_at hp (le_refl one) ix⟩

#print axioms integer_lift_at
#print axioms integer_lift

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
