import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.PowerMultiples
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalBinomialWeights
import IPRADerivations.Combinatorics.NewtonShiftScale

/-! # Rational normalization of the Newton coefficients

At index m we use the negative coefficient of degree m+1 divided by
N(m+1)(m+2)!. Clearing this denominator in a binomial transform
restores the integer shift weights of the next degree. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized

open_ipra
open LeanProofs.IPRA.Combinatorics.NewtonBernoulli
  (beta subst_beta shiftWeight shiftScale subst_shiftScale shiftScale_pos shiftScale_weight)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open LeanProofs.IPRA.Analysis
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArithmetic (multiply)
open RationalBinomial (coeff)
open RationalIntegerNormalization (integerCode normalize subst_normalize normalize_integer)
open RationalNaturalFractions (multiply_normalized_nat)
open RationalNormalForm (wellFormed normalize_well_formed)
open RationalSignedInteger (natCode natCode_congr natCode_multiply normalize_one code_mul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N m i : PTm n}

def denominator (N m : PTm n) := N * shiftScale m
ipra_subst denominator [subst_shiftScale]

def value (N m a : PTm n) := normalize (-(beta N (succ m) a)) (denominator N m)
ipra_subst value [subst_normalize,ZT.subst_neg,subst_beta,subst_denominator]

theorem denominator_pos (m : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] le one (denominator N m) :=
  Common.one_le_mul _ _ hn (shiftScale_pos m)

theorem value_guard (m a : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] wellFormed (value N m a) :=
  normalize_well_formed _ _ (denominator_pos m hn)

theorem clear (m a : PTm n) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] multiply (natCode (denominator N m)) (value N m a) ≐
      integerCode (-(beta N (succ m) a)) := by
  have hd := denominator_pos m hn
  refine ipra_chain [multiply_commutative _ _,
    ← multiply_normalized_nat (-(beta N (succ m) a)) _ (denominator N m) hd,
    normalize_integer _ _ _ hd ?_]
  ipra_lc

theorem clear_term (a : PTm n) (hn : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] le i m) :
    Γ ⊢[PRAAx] multiply (natCode (denominator N m)) (multiply (coeff m i) (value N i a)) ≐
      integerCode (-(ZT.ofNat (shiftWeight (succ m) (succ i)) * beta N (succ i) a)) := by
  let w := shiftWeight (succ m) (succ i)
  have factor : Γ ⊢[PRAAx] denominator N m * gb m i ≐ w * denominator N i :=
    ipra_chain [mul_assoc N (shiftScale m) (gb m i),
      congrMul (.eqRefl N) (shiftScale_weight hi).eqSymm,
      ← mul_assoc N (shiftScale i) w, mul_comm _ _]
  have codes : Γ ⊢[PRAAx] multiply (natCode (denominator N m)) (coeff m i) ≐
      multiply (natCode w) (natCode (denominator N i)) :=
    ipra_chain [natCode_multiply _ _, natCode_congr factor, ← natCode_multiply _ _]
  exact ipra_chain [
    ← multiply_associative _ _ _,
    multiply_congr codes (.eqRefl _),
    multiply_associative _ _ _,
    multiply_congr (normalize_one (ZT.ofNat w)) (clear i a hn),
    code_mul (ZT.ofNat w) (-(beta N (succ i) a))]

#print axioms subst_denominator
#print axioms subst_value
#print axioms denominator_pos
#print axioms value_guard
#print axioms clear
#print axioms clear_term

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonNormalized
