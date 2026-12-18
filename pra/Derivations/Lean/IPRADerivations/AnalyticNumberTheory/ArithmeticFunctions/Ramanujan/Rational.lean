import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Norm
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.Invariance
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSignedSquares
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedRank

/-! # Rational Ramanujan sums for finite orbit and rank calculations -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSignedSquares (encode encode_at encode_nat squares_nat)
open RationalIntegerNormalization (integerCode integerCode_congr)
open GaussianRationalSyntheticBounds (natCode)
open RationalSignedPairing (squares)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P a p N : PTm n}

def rational : PTm 2 := encode samples

theorem rational_at (k P : PTm n) :
    inst2 rational k P = integerCode (signed P k) := by
  rw [rational,encode_at,samples_at]

theorem rational_zero (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] inst2 rational zero P ≐ natCode (phi P) := by
  rw [rational_at]
  exact encode_nat (signed_zero hp)

theorem rational_squares (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] squares rational P P ≐ natCode (P*phi P) :=
  squares_nat _ _ _ (sum_squares hp)

theorem rational_budget (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] RationalTranslatedRank.budget rational P P (phi P) :=
  .andI (RationalDivision.rationalEq_of_eq (rational_zero hp))
    (RationalPositiveDefiniteInverse.rationalLE_of_rationalEq_right
      (RationalDivision.rationalEq_of_eq (rational_squares hp)) (RationalArgmin.reflexive _))

theorem rational_unit (k : PTm n) (hp : Γ ⊢[PRAAx] le one P)
    (ha : Γ ⊢[PRAAx] gcd P a ≐ one) :
    Γ ⊢[PRAAx] inst2 rational (rem (a*k) P) P ≐ inst2 rational k P := by
  rw [rational_at,rational_at]
  exact integerCode_congr (signed_unit k hp ha)

theorem rational_frobenius (i k : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] le one N) :
    let L := monus (pw p N) one
    Γ ⊢[PRAAx] inst2 rational (rem (pw p i*k) L) L ≐ inst2 rational k L := by
  intro L
  rw [rational_at,rational_at]
  exact integerCode_congr (signed_frobenius i k hp hn)

#print axioms rational_budget
#print axioms rational_frobenius

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
