import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalScalarDeterminantGaussianEmbedding
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalDividedPowers
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Foundations.GuardedTotalization
import IPRADerivations.Foundations.BoundedFormulas

/-! # A rational product with two constant blocks

The first `r` entries have value `a`, the rest have value `b`.
The product has the exact code of `a^r b^(N-r)`, including when either
block is empty. The two inputs can be arbitrary rational codes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalTwoBlockProduct

open_ipra
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open LeanProofs.IPRA.Foundations.BoundedFormulas (sg_of_pos sg_of_zero)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalScalarDeterminantGaussianEmbedding (product productF subst_product product_zero product_succ)
open RationalScalarPowerGaussianEmbedding (power power_zero power_succ power_canonical subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def value (r a b i : PTm n) := sel (Signum.sg (monus r i)) a b
def data (r a b : PTm n) := pairT r (pairT a b)
def body : PTm 2 := value (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0)
ipra_subst value [sel]
ipra_subst data

private theorem lookup (r a b i : PTm n) :
    Γ ⊢[PRAAx] inst2 body i (data r a b) ≐ value r a b i := by
  ipra_eval [body,data,subst_value]

theorem before {i r : PTm n} (a b : PTm n) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] inst2 body i (data r a b) ≐ a :=
  (lookup _ _ _ _).eqTrans (sel_one (sg_of_pos (Common.monus_succ_of_lt hi)))

theorem after {i r : PTm n} (a b : PTm n) (hi : Γ ⊢[PRAAx] le r i) :
    Γ ⊢[PRAAx] inst2 body i (data r a b) ≐ b :=
  (lookup _ _ _ _).eqTrans (sel_zero (sg_of_zero hi))

theorem first_product (r a b i : PTm n) (hi : Γ ⊢[PRAAx] le i r) :
    Γ ⊢[PRAAx] product body i (data r a b) ≐ power a i := by
  ipra_induct_upto i using [subst_product,subst_data,subst_power]
  · exact (product_zero _ _).eqTrans (power_zero _).eqSymm
  · ipra_step [ih,hj] with [hi] using [subst_product,subst_data,subst_power,subst_le]
    exact (product_succ _ _ _).eqTrans ((multiply_congr ih (before _ _ (le_trans hj hi))).eqTrans
      (power_succ _ _).eqSymm)

theorem append (r a b k : PTm n) :
    Γ ⊢[PRAAx] product body (r+k) (data r a b) ≐ multiply (power a r) (power b k) := by
  ipra_induct k using [subst_product,subst_data,subst_power,subst_multiply]
  · ipra_rw [add_zero,power_zero] using [subst_product,subst_multiply]
    exact (first_product _ _ _ _ (le_refl _)).eqTrans
      (RationalSumConstants.multiply_one_right _ (power_canonical _ _)).eqSymm
  · ipra_step [ih] using [subst_product,subst_data,subst_power,subst_multiply]
    ipra_rw [add_succ,product_succ,ih,after _ _ (le_add_right _ _),power_succ]
      using [subst_product,subst_multiply]
    exact multiply_associative _ _ _

theorem split (r a b N : PTm n) (hr : Γ ⊢[PRAAx] le r N) :
    Γ ⊢[PRAAx] product body N (data r a b) ≐ multiply (power a r) (power b (monus N r)) :=
  (congrAp2 (productF body) (eq_add_of_le hr) (.eqRefl _)).eqTrans (append _ _ _ _)

#print axioms split

end LeanProofs.IPRA.Analysis.RationalTwoBlockProduct
