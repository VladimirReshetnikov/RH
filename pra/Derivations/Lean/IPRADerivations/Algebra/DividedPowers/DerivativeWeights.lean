import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ExponentialWeightFactorial
import IPRADerivations.Algebra.FiniteSeries.LogWeightRows
import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Combinatorics.BinomialOne
import IPRADerivations.DiophantineNumberTheory.ModularCertificate

/-! # Factorial weights on arbitrary modular coefficients

The weight at i represents p^i/i!. Differentiating the weighted
sequence introduces a factor p. Only residues of the weights matter. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Analysis.ExponentialScalar
open Coefficients
open Primes (prime)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_one)

theorem derivative_weight_one (p k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (weight p k (one+one) one) (pw p k) ≐ rem p (pw p k) := by
  have f : Γ ⊢[PRAAx] fact one ≐ one :=
    (fact_succ zero zero).eqTrans ((Common.mul_one_right _).eqTrans (fact_zero zero))
  have prod := (congrMul (.eqRefl (weight p k (one+one) one)) f).eqTrans (Common.mul_one_right _)
  exact (congrAp2 remF prod.eqSymm (.eqRefl _)).eqTrans
    ((weight_factorial p k one hp).eqTrans (congrAp2 remF (pw_one _) (.eqRefl _)))

variable [Coefficients] [ModularCoefficients]

theorem factorial_weight_scale (p k F i A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (weight p k (i+i) i) (coeffScale q F (fact i) A) ≐
      coeffScale q F (pw p i) A := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact (scale_mul _ _ _ _ _ pos).eqTrans
    (coeff_scale_residue _ _ _ _ _ pos (weight_factorial _ _ _ hp))

theorem derivative_weight_zero (p k F A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] coeffScale (pw p k) F (weight p k (zero+zero) zero) A ≐
      coeffScale (pw p k) F one A := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine coeff_scale_residue _ _ _ _ _ pos ?_
  have eq := weight_factorial p k zero hp
  have f : Γ ⊢[PRAAx] fact zero ≐ one := fact_zero zero
  have prod := (congrMul (.eqRefl (weight p k (zero+zero) zero)) f).eqTrans (Common.mul_one_right _)
  exact (congrAp2 remF prod.eqSymm (.eqRefl _)).eqTrans
    (eq.eqTrans (congrAp2 remF (pw_zero _) (.eqRefl _)))

theorem derivative_weight_step (p k F i A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (succ i) (coeffScale q F (weight p k (succ i+succ i) (succ i)) A) ≐
      coeffScale q F p (coeffScale q F (weight p k (i+i) i) A) := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have add : Γ ⊢[PRAAx] one+i ≐ succ i :=
    (add_comm _ _).eqTrans (succ_eq_add_one i).eqSymm
  have b := (binom_one (one+i) (le_add_right _ _) (Γ := Γ)).eqTrans add
  have small := derivative_weight_one p k hp
  have split := weight_product p k one i hp
  ipra_rw [b,add] at split using [subst_weight,rem]
  refine (scale_mul _ _ _ _ _ pos).eqTrans (Prf.eqTrans ?_ (scale_mul _ _ _ _ _ pos).eqSymm)
  refine coeff_scale_residue _ _ _ _ _ pos ?_
  refine (congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans (split.eqTrans ?_)
  exact LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate.rem_mul_congr2 (Common.pos_of_one_le pos) small (.eqRefl _)



theorem derivative_constant (p k F i b : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] coeffScale (pw p k) F one b ≐ b) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (weight p k (i+i) i) (inst2 constantBody i (constantData q F b)) ≐
      inst2 constantBody i (constantData q F b) := by
  dsimp only
  ipra_cases (zero_or_succ i) as [z,s] with [hp,hb]
  · ipra_rw [z,constant_zero] using [subst_coeffScale,subst_inst2,subst_weight]
    exact (derivative_weight_zero _ _ _ _ hp).eqTrans hb
  · ipra_rw [s,constant_succ] using [subst_coeffScale,subst_inst2,subst_weight]
    exact scalar_zero_vec _ _ _

#print axioms derivative_weight_one
#print axioms factorial_weight_scale
#print axioms derivative_weight_zero
#print axioms derivative_weight_step
#print axioms derivative_constant

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
