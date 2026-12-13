import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeAppend

/-! At a power vector the monomial is the univariate power whose
exponent is the original radix word. -/

set_option autoImplicit false
set_option maxHeartbeats 1160000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalReciprocal (power subst_power power_zero)
open GaussianRationalPowerAlgebra (power_add power_composition)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalFillingKronecker (substitutedExponent)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open MonomialValue (monomial subst_monomial digit_at)
open private degree_counts_at from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingTraceLabelCounts
open private exponent_body_at from IPRADerivations.Foundations.KroneckerSubstitution

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem power_monomial_prefix (b y N e i : PTm n) (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] monomial (powerVector b y N) b i e ≐
      power y (substitutedExponent (degreeCounts b e N) b i) := by
  ipra_induct_upto i using [subst_monomial,subst_powerVector,subst_power,substitutedExponent,
    subst_degreeCounts]
  · refine (GaussianRationalFiniteProduct.product_zero _ _).eqTrans ?_
    exact (power_zero _).eqSymm.eqTrans
      (congrAp2 GaussianRationalReciprocal.powerF (sum_zero _ _).eqSymm (.eqRefl _))
  · ipra_step [ih,hj] with [hi] using [subst_monomial,subst_powerVector,subst_power,
      substitutedExponent,subst_degreeCounts]
    ipra_scope j sh Δ
    have h := le_trans hj hi
    let A := degreeCounts (sh b) (sh e) (sh N)
    have step : Δ ⊢[PRAAx] substitutedExponent A (sh b) (succ j) ≐
        substitutedExponent A (sh b) j + pw (sh b) j * Probability.ProductPower.dg (sh b) j (sh e) := by
      refine (sum_succ' _ _ _).eqTrans ?_
      exact congrAdd (.eqRefl _) ((exponent_body_at A (sh b) j).eqTrans
        ((congrMul (degree_counts_at _ _ _ _ h) (.eqRefl _)).eqTrans (mul_comm _ _)))
    refine (GaussianRationalFiniteProduct.product_succ _ _ _).eqTrans ?_
    refine Prf.eqTrans ?_ (congrAp2 GaussianRationalReciprocal.powerF step.eqSymm (.eqRefl _))
    refine Prf.eqTrans ?_ (power_add _ _ _).eqSymm
    refine qmul_congr ih ((digit_at _ _ _ _).eqTrans ?_)
    exact (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) (power_vector_at _ _ _ _ h)).eqTrans
      (power_composition _ _ _)

theorem power_monomial (T y N e k : PTm n) (w : Γ ⊢[PRAAx] degreeWord T N e k) :
    Γ ⊢[PRAAx] monomial (powerVector (succ T) y N) (succ T) N e ≐ power y e :=
  (power_monomial_prefix _ _ _ _ _ (le_refl _)).eqTrans
    (congrAp2 GaussianRationalReciprocal.powerF w.andE₁ (.eqRefl _))

#print axioms power_monomial_prefix
#print axioms power_monomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
