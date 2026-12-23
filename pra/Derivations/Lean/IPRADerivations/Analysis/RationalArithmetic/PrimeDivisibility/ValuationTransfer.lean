import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.Agreement
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScalarResidueValuation

/-! # Transferring a signed valuation bound by modular agreement

For a bound `k = s − d`, compare the multiples by `p^d` at precision `s`.
Agreement gives the required divisibility of the difference even if the
individual rational codes are unreduced or have denominators divisible by `p`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply negative)
open RationalAlgebra (add_congr multiply_add multiply_negative)
open RationalDivision (subtract add_subtract_cancel rationalEq_recode rationalEq_of_eq
  rationalEq_symm rationalEq_trans)
open RationalPrimeSumFloor (atLeast floor_of_equal)
open RationalPrimeValuationOrder (atLeast_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p x y : PTm n} {k : ZT n}

theorem atLeast_subtract_of_scaled_agreement (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k.pos (multiply (natCode (pw p k.neg)) x)
      (multiply (natCode (pw p k.neg)) y)) :
    Γ ⊢[PRAAx] atLeast p k (subtract x y) := by
  let c := natCode (pw p k.neg)
  have d : Γ ⊢[PRAAx] sDivisible p k.pos (multiply c (subtract x y)) :=
    sDivisible_congr p k.pos ((multiply_add c x (negative y)).eqTrans
      (add_congr (.eqRefl _) (multiply_negative c y))).eqSymm h
  have test := scalar_residue_dvd_iff p k.pos k.pos (multiply c (subtract x y)) hp (le_refl _) d.andE₁
  exact cleared_atLeast_of_scalar_residue p k.pos k.pos (subtract x y) (δ := k.neg)
    hp (le_refl _) d.andE₁ (test.iffMpr d.andE₂)

theorem atLeast_of_scaled_agreement (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] agreesAt p k.pos (multiply (natCode (pw p k.neg)) x)
      (multiply (natCode (pw p k.neg)) y))
    (hy : Γ ⊢[PRAAx] atLeast p k y) :
    Γ ⊢[PRAAx] atLeast p k x := by
  have d := atLeast_subtract_of_scaled_agreement (k := k) hp h
  refine floor_of_equal p x _ k hp ?_ (atLeast_add hp d hy)
  exact rationalEq_symm (rationalEq_trans (rationalEq_of_eq (add_subtract_cancel x y))
    (rationalEq_recode x))

#print axioms atLeast_subtract_of_scaled_agreement
#print axioms atLeast_of_scaled_agreement

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
