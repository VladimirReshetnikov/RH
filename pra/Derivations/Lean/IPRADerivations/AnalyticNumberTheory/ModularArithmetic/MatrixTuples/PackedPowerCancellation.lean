import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCongruenceGain
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedScalarPrecision
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes
import IPRADerivations.Core.Chain

/-! # Cancelling a scalar while lowering the modulus

Over Q = a p, aX = 0 forces X to vanish modulo p. Multiplication
by the identity first puts any input code in the range needed for
scalar cancellation and leaves the reduced matrix unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p Q a u m d X : PTm n}

theorem cancel_scalar_factor (hp : Γ ⊢[PRAAx] le two p) (hQ : Γ ⊢[PRAAx] le two Q)
    (ha : Γ ⊢[PRAAx] le one a) (e : Γ ⊢[PRAAx] Q ≐ a*p)
    (kill : Γ ⊢[PRAAx] mul Q m m d (scalarMatrix Q m a) X ≐ zero) :
    Γ ⊢[PRAAx] changeBase Q p m d X ≐ zero := by
  have l := le_trans Common.one_le_two hp
  have q := le_trans Common.one_le_two hQ
  have div := dvd_of_multiple (e.eqTrans (IPRA.mul_comm _ _))
  have hx := mul_lt m m d (unit Q m) X q
  have same := (changeBase_mul m m d (unit Q m) X l q div).eqTrans
    ((mul_eq p m m d (changeBase_unit m hp hQ) (.eqRefl _)).eqTrans
      (unit_mul hp (changeBase_lt Q m d X l)))
  refine same.eqSymm.eqTrans (Prf.eqTrans
    (reduce_of_scalar_eq hQ l ha e hx (zero_lt m d q) ?_) (changeBase_zero m d l q))
  exact ipra_chain [← scalarMatrix_slide a hQ hx,← mul_assoc m m m d _ _ _ q,
    mul_eq Q m m d (mul_unit hQ (scalarMatrix_lt m a q)) (.eqRefl X),
    kill,← zero_mul_matrix m d d (scalarMatrix Q d a) q]

theorem cancel_power_scalar (hp : Γ ⊢[PRAAx] prime p)
    (kill : Γ ⊢[PRAAx] mul (pw p (succ u)) m m d (scalarMatrix (pw p (succ u)) m (pw p u)) X ≐ zero) :
    Γ ⊢[PRAAx] changeBase (pw p (succ u)) p m d X ≐ zero :=
  cancel_scalar_factor hp.andE₁ (le_trans hp.andE₁ (le_base_pw (Common.one_le_succ u)))
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) u) (pw_succ p u) kill

#print axioms cancel_scalar_factor
#print axioms cancel_power_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
