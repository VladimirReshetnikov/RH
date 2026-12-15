import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaleCancellation

/-! # Precision gained by multiplication by p^h

Truncated subtraction permits h to exceed the target precision.
At equal precision and exponent this tests integrality of the difference. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.RationalPrimeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply add_guard)
open RationalAlgebra (multiply_associative multiply_congr multiply_commutative multiply_add multiply_negative add_congr)
open LeanProofs.IPRA.Foundations.GapDecision (zabs_ofNat)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem allowance_precision (p K h x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] agreesAt p (monus K h) x y) :
    Γ ⊢[PRAAx] agreesAt p K (multiply (natCode (pw p h)) x) (multiply (natCode (pw p h)) y) := by
  have fac : Γ ⊢[PRAAx] sDivisible p h (natCode (pw p h)) :=
    sDivisible_normalize hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)
      (dvd_congr (zabs_ofNat _).eqSymm (LeanProofs.IPRA.DiophantineNumberTheory.Coprime.dvd_of_eq'
        (Common.pos_pw (Common.pos_of_two_le hp.andE₁) h) (w := one) (Common.mul_one_right _).eqSymm))
  refine sDivisible_congr _ _ ((multiply_add _ _ _).eqTrans
    (add_congr (.eqRefl _) (multiply_negative _ _))) ?_
  exact sDivisible_mono hp (Common.le_add_monus K h) (sDivisible_multiply hp fac eq)

theorem scale_swap (a b x : PTm n) :
    Γ ⊢[PRAAx] multiply a (multiply b x) ≐ multiply b (multiply a x) :=
  (multiply_associative _ _ _).eqSymm.eqTrans
    ((multiply_congr (multiply_commutative _ _) (.eqRefl _)).eqTrans (multiply_associative _ _ _))

theorem paid_agreement (p K h c x z y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (read : Γ ⊢[PRAAx] agreesAt p K (multiply (natCode c) x) z)
    (eq : Γ ⊢[PRAAx] agreesAt p (monus K h) z (multiply (natCode c) y)) :
    Γ ⊢[PRAAx] agreesAt p K (multiply (natCode c) (multiply (natCode (pw p h)) x))
      (multiply (natCode c) (multiply (natCode (pw p h)) y)) :=
  agree_congr (scale_swap _ _ _) (scale_swap _ _ _) (allowance_precision _ _ _ _ _ hp
    (agree_chain hp (sDivisible_mono hp (Common.monus_le_self K h) read) eq))

#print axioms allowance_precision
#print axioms scale_swap
#print axioms paid_agreement

theorem clear_agreement (p d x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] agreesAt p d (multiply (natCode (pw p d)) x) (multiply (natCode (pw p d)) y)) :
    Γ ⊢[PRAAx] agreesAt p zero x y := by
  refine cancel_divisible_power p zero d _ hp (add_guard _ _) ?_
  exact sDivisible_congr_all (.eqRefl p) (zero_add d).eqSymm
    ((multiply_add _ _ _).eqTrans (add_congr (.eqRefl _) (multiply_negative _ _))).eqSymm e

theorem cleared_of_agreement (p d x y : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] agreesAt p zero x y) :
    Γ ⊢[PRAAx] agreesAt p d (multiply (natCode (pw p d)) x) (multiply (natCode (pw p d)) y) :=
  allowance_precision p d d x y hp (sDivisible_congr_exp p _ (monus_self d).eqSymm e)

#print axioms clear_agreement
#print axioms cleared_of_agreement

end LeanProofs.IPRA.Analysis.RationalPrimeDivisibility
