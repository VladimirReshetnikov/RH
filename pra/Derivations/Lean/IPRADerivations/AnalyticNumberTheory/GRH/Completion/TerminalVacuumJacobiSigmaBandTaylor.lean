import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandConflict
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! Evaluate the actual positive Taylor polynomial through degree two on a rational radius. All three summands are retained in a common fraction. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandTaylor

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_multiply radius_congr radius_power radius_one)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianRationalPolynomialExponential (scalarSum scalar_sum_succ scalar_sum_zero inverseFactorial)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalReciprocal (power)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def numerator (a b : PTm n) := two*(b*b)+two*(a*b)+a*a
def denominator (b : PTm n) := two*(b*b)

private theorem monomial (a b j : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (inverseFactorial j) (power (radiusPoint a b) j) ≐
      radiusPoint (pw a j) (fact j*pw b j) := by
  have h : Γ ⊢[PRAAx] inverseFactorial j ≐ radiusPoint one (fact j) := .eqRefl _
  exact (qmul_congr h (radius_power a b j hb)).eqTrans
    ((radius_multiply _ _ _ _ (GaussianRationalPolynomialExponential.factorial_positive j)
      (GaussianFactorBudget.power_positive _ _ hb)).eqTrans (radius_congr (one_mul _) (.eqRefl _)))

theorem quadratic (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] scalarSum (radiusPoint a b) two ≐ radiusPoint (numerator a b) (denominator b) := by
  let q := radiusPoint a b
  let B := denominator b
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ hb hb)
  have f : Γ ⊢[PRAAx] fact one ≐ one :=
    (fact_succ zero zero).eqTrans ((congrMul (fact_zero zero) (.eqRefl _)).eqTrans (by ipra_ring))
  have g : Γ ⊢[PRAAx] fact two ≐ two :=
    (fact_succ one zero).eqTrans ((congrMul f (.eqRefl _)).eqTrans (one_mul _))
  have e0 : Γ ⊢[PRAAx] scalarSum q zero ≐ radiusPoint B B :=
    (scalar_sum_zero q).eqTrans (radius_one.eqSymm.eqTrans
      ((radius_rescale one one B (le_refl _) hB).eqSymm.eqTrans (radius_congr (one_mul _) (one_mul _))))
  have e1 : Γ ⊢[PRAAx] qmul (inverseFactorial one) (power q one) ≐ radiusPoint (two*(a*b)) B := by
    refine (monomial a b one hb).eqTrans ((radius_congr ?_ ?_).eqTrans
      ((radius_rescale a b (two*b) hb (Common.one_le_mul _ _ Common.one_le_two hb)).eqSymm.eqTrans
        (radius_congr (by ipra_ring) (by unfold B denominator; ipra_ring))))
    · exact (pw_succ a zero).eqTrans ((congrMul (pw_zero _) (.eqRefl _)).eqTrans (one_mul _))
    · exact (congrMul f ((pw_succ b zero).eqTrans ((congrMul (pw_zero _) (.eqRefl _)).eqTrans
        (one_mul _)))).eqTrans (one_mul _)
  have e2 : Γ ⊢[PRAAx] qmul (inverseFactorial two) (power q two) ≐ radiusPoint (a*a) B := by
    refine (monomial a b two hb).eqTrans (radius_congr ?_ (congrMul g ?_))
    · ipra_pow_eq
    · ipra_pow_eq
  have t := (scalar_sum_succ q zero).eqTrans
    ((qadd_congr e0 e1).eqTrans (radius_add_same _ _ _ hB))
  exact (scalar_sum_succ q one).eqTrans ((qadd_congr t e2).eqTrans (radius_add_same _ _ _ hB))

#print axioms quadratic

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandTaylor
