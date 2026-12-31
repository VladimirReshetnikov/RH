import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalPowerBounds.RationalPowerOrder
import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.Primes

/-! # Factorial weights of rational monomials

Each weight has the form of an exponential series term with a natural
coefficient. Clearing the factorial preserves order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFactorialProduct

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (fact_pos)
open Products (fact)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalArithmetic (multiply subst_multiply multiply_guard)
open RationalDivision (positive positive_nonzero divide subst_divide multiply_divide_cancel)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (cancel_positive_rationalLE product_nonneg positive_nonneg positive_reciprocal)
open RationalRepresentationOrder (natCode_nonneg_rat positive_natCode_of_pos)
open RationalScalarPowerGaussianEmbedding (power subst_power)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F r d a : PTm n}

def weight (F r d : PTm n) :=
  divide (multiply (natCode F) (power r d)) (natCode (fact d))

ipra_subst weight [subst_divide,subst_multiply,subst_natCode,subst_power,fact]

def terms (F r d : PTm 2) : PTm 2 := weight F r d

theorem terms_at (F r d : PTm 2) (j z : PTm n) :
    inst2 (terms F r d) j z = weight (inst2 F j z) (inst2 r j z) (inst2 d j z) := by
  simp only [terms,inst2,subst_weight]

theorem factorial_positive (d : PTm n) :
    Γ ⊢[PRAAx] positive (natCode (fact d)) :=
  positive_natCode_of_pos (Common.one_le_of_pos (fact_pos d))

theorem weight_cancel (F r d : PTm n) :
    Γ ⊢[PRAAx] multiply (natCode (fact d)) (weight F r d) ≐
      multiply (natCode F) (power r d) :=
  (RationalAlgebra.multiply_commutative _ _).eqTrans
    ((multiply_divide_cancel _ _ (positive_nonzero (factorial_positive d))).eqTrans
      (RationalNormalForm.normalize_fixed_point _ (multiply_guard _ _)))

theorem le_weight_of_mul_le (h : Γ ⊢[PRAAx] rationalLE (multiply (natCode (fact d)) a)
    (multiply (natCode F) (power r d))) :
    Γ ⊢[PRAAx] rationalLE a (weight F r d) :=
  cancel_positive_rationalLE (factorial_positive d)
    (rationalLE_congr (.eqRefl _) (weight_cancel F r d).eqSymm h)

theorem weight_nonnegative (F d : PTm n) (h : Γ ⊢[PRAAx] rationalLE scalarZero r) :
    Γ ⊢[PRAAx] rationalLE scalarZero (weight F r d) :=
  product_nonneg (product_nonneg (natCode_nonneg_rat F) (RationalPowerOrder.rational_power_nonneg h d))
    (positive_nonneg (positive_reciprocal (factorial_positive d)))

#print axioms subst_weight
#print axioms terms_at
#print axioms factorial_positive
#print axioms weight_cancel
#print axioms le_weight_of_mul_le
#print axioms weight_nonnegative

end LeanProofs.IPRA.Analysis.RationalFactorialProduct
