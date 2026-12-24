import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedWeights
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonUnitSplits

/-! # Weighted entries of the reflected and inverse Newton rows -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.BinomialLinear (sign)
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli (beta)
open ModularArithmetic (inverseResidue)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (add multiply)
open RationalIntegerNormalization (integerCode)
open RationalSignedInteger (natCode normalize_one weighted_eq_mul weighted_eq_add)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N s v i : PTm n}

theorem weighted_reflected_sum (e X : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hs : Γ ⊢[PRAAx] lt s N) (us : Γ ⊢[PRAAx] gcd s N ≐ one)
    (uv : Γ ⊢[PRAAx] gcd v N ≐ one) :
    Γ ⊢[PRAAx] add (multiply (integerCode (g N e (rem (s*v) N))) X)
      (multiply (integerCode (sign (succ e)))
        (multiply (integerCode (g N e (rem (monus N s * v) N))) X)) ≐
      multiply (natCode two) (multiply (integerCode (beta N (succ e) (rem (s*v) N))) X) :=
  (weighted_eq_mul X (reflected_sum e hN hs us uv)).eqTrans
    (multiply_congr (normalize_one (ZT.ofNat two)).eqSymm (.eqRefl _))

theorem weighted_inverse_split (e X : PTm n) (hN : Γ ⊢[PRAAx] le two N)
    (hv : Γ ⊢[PRAAx] lt v N) (uv : Γ ⊢[PRAAx] gcd v N ≐ one)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] add (multiply (integerCode (g N e (rem (inverseResidue v N * i) N))) X)
      (multiply (integerCode (sign (succ e))) (multiply (integerCode (ZT.ofNat (eqb i v))) X)) ≐
      add (multiply (integerCode (beta N (succ e) (rem (inverseResidue v N * i) N))) X)
        (multiply (integerCode (ZT.ofNat (eqb i (monus N v)))) X) :=
  weighted_eq_add X (inverse_split e hN hv uv hi)

#print axioms weighted_reflected_sum
#print axioms weighted_inverse_split

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
