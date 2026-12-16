import IPRADerivations.Algebra.FiniteSeries.MonicFrobenius
import IPRADerivations.Algebra.FiniteSeries.MonicRelations
import IPRADerivations.Algebra.FiniteSeries.MonicEvaluation
import IPRADerivations.Algebra.FiniteSeries.ScalarCharacter
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits
import IPRADerivations.Core.ParityArith
import IPRADerivations.Foundations.NumeralPrimes

/-! # A square root of one in the algebra of `x⁴ = 63` is a scalar

Modulo a prime `p = 4j + 1`, the generator `X` of the algebra of `X⁴ = 63`
satisfies `X^p = ζ·X` with `ζ = 63^j` (`generator_frobenius`). If
`b² = 1` then `b^p = b` (`square_one_frobenius`), while Frobenius sends
`b = Σ b_i·X^i` to `Σ b_i·ζ^i·X^i` (`packed_eval_frobenius`). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open Coefficients MonicCoefficients
open LeanProofs.IPRA.Algebra.PolynomialWords (weightedRoot weighted_root_lt)
open LeanProofs.IPRA.Algebra.FiniteAlgebra.MonicBasis (basis)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (num_le)

variable [Coefficients] [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `X^p = 63^j·X¹` for the generator of `X⁴ = 63` and `p = 4j + 1`. -/
theorem generator_frobenius (p j : PTm n) (h2 : Γ ⊢[PRAAx] le two p)
    (split : Γ ⊢[PRAAx] p ≐ num 4 * j + one) :
    let F : PTm n := num 4
    let W := weightedRoot p (num 63) one
    let X := basis p F one
    Γ ⊢[PRAAx] coeffPower p F W zero X p ≐
      coeffScale p F (pw (num 63) j) (coeffPower p F W zero X one) := by
  intro F W X
  have hF : Γ ⊢[PRAAx] le one F := num_le (a := 1) (b := 4) (by decide)
  have hF2 : Γ ⊢[PRAAx] le two F := num_le (a := 2) (b := 4) (by decide)
  have pos := le_trans Common.one_le_two h2
  have hW : Γ ⊢[PRAAx] lt W (pw p F) := weighted_root_lt p (num 63) F one pos hF
  have four := weighted_root_power p (num 63) F zero one h2 hF2
  have e63 : Γ ⊢[PRAAx] num 63 * one ≐ num 63 := (mul_comm _ _).eqTrans (one_mul _)
  have root : Γ ⊢[PRAAx] coeffPower p F W zero X F ≐ coeffScalar p F W zero (num 63) := by
    refine four.eqTrans ((scale_mul _ _ _ _ _ pos).eqTrans ?_)
    show Γ ⊢[PRAAx] coeffScale p F (num 63 * one) (coeffUnit p F W zero) ≐
      coeffScale p F (num 63) (coeffUnit p F W zero)
    ipra_rw [e63] using [subst_coeffScale]
  have pow4j : Γ ⊢[PRAAx] coeffPower p F W zero X (F * j) ≐ coeffScalar p F W zero (pw (num 63) j) :=
    (coeff_power_mul p F W zero X F j h2 hF hW).eqTrans
      ((coeff_power_congr _ _ _ _ root (.eqRefl _)).eqTrans (coeff_scalar_power p F W zero _ j h2 hF hW))
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) split).eqTrans ?_
  refine (coeff_power_add p F W zero X (F * j) one h2 hF hW).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ pow4j (.eqRefl _)).eqTrans ?_
  exact (coeff_scalar_left _ _ _ _ _ _ _ pos).eqTrans
    (scalar_right_congr _ _ _ (coeff_power_unit _ _ _ _ _ _ h2 hF hW))

/-- A unit-fixed `b` with `b² = 1` is fixed by Frobenius at an odd prime. -/
theorem square_one_frobenius (p F R S b : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) (hodd : Γ ⊢[PRAAx] par p ≐ one)
    (fix : Γ ⊢[PRAAx] coeffMul p F R S (coeffUnit p F R S) b ≐ b)
    (sq : Γ ⊢[PRAAx] coeffMul p F R S (coeffUnit p F R S) (coeffMul p F R S b b) ≐ coeffUnit p F R S) :
    Γ ⊢[PRAAx] coeffPower p F R S b p ≐ b := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  let u := coeffUnit p F R S
  have bb : Γ ⊢[PRAAx] coeffMul p F R S b b ≐ u :=
    (mul_pair_congr _ _ _ _ fix.eqSymm (.eqRefl _)).eqTrans
      ((coeff_mul_assoc _ _ _ _ _ _ _ h2 hF hR).eqTrans sq)
  have p1 : Γ ⊢[PRAAx] coeffPower p F R S b one ≐ b :=
    (coeff_power_succ _ _ _ _ _ _).eqTrans
      ((mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _) (.eqRefl _)).eqTrans fix)
  have p2 : Γ ⊢[PRAAx] coeffPower p F R S b two ≐ u :=
    (coeff_power_succ _ _ _ _ _ _).eqTrans ((mul_pair_congr _ _ _ _ p1 (.eqRefl _)).eqTrans bb)
  have even : Γ ⊢[PRAAx] coeffPower p F R S b (two * half p) ≐ u :=
    (coeff_power_mul _ _ _ _ _ _ _ h2 hF hR).eqTrans
      ((coeff_power_congr _ _ _ _ p2 (.eqRefl _)).eqTrans (coeff_unit_power _ _ _ _ _ h2 hF hR))
  refine (coeff_power_congr _ _ _ _ (.eqRefl _) (odd_of hodd)).eqTrans ?_
  refine (coeff_power_add _ _ _ _ _ _ _ h2 hF hR).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ even p1).eqTrans fix

#print axioms generator_frobenius
#print axioms square_one_frobenius

end LeanProofs.IPRA.Algebra.FiniteSeries
