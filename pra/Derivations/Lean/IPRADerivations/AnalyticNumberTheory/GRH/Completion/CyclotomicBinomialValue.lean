import IPRADerivations.Analysis.Polynomials.Horner.GaussianRationalPowerMinusOne
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalReciprocal
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianRationalFiniteProduct
import IPRADerivations.Core.BinderTactics
import IPRADerivations.Core.RewriteTactics

/-! The value of the literal monomial and cyclotomic binomial at
an arbitrary Gaussian rational argument. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicBinomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul evaluate horner horner_zero horner_succ)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalMetric (qsub qnegative)
open GaussianRationalReciprocal (power power_zero power_succ)

local notation "binomial" => GaussianRationalPowerMinusOne.polynomial
local notation "monomial" => GaussianRationalPowerMinusOne.monomial

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The prefix law of the Horner evaluation of `1, 0, …, 0`. -/
def monomialLaw (m z j : PTm n) : Fm PTm n :=
  le j m ⟶ horner (monomial m) z (succ j) ≐ power z j

ipra_subst monomialLaw

theorem monomial_law_zero (m z : PTm n) : Γ ⊢[PRAAx] monomialLaw m z zero :=
  .impI ((horner_succ _ _ _).eqTrans ((qadd_congr ((qmul_congr (horner_zero _ _) (.eqRefl _)).eqTrans
      (GaussianRationalSyntheticDivision.qmul_zero_left _))
      ((GaussianRationalPowerMinusOne.coefficient_at m zero (zero_lt_succ _)).eqTrans
        (RationalArithmetic.select_zero _ _ _ Signum.sg_zero))).eqTrans
    ((GaussianRationalSyntheticDivision.qzero_add _ GaussianRationalSyntheticDivision.qone_canonical).eqTrans
      (power_zero z).eqSymm)))

theorem monomial_law_step (m z j : PTm n) (ih : Γ ⊢[PRAAx] monomialLaw m z j) :
    Γ ⊢[PRAAx] monomialLaw m z (succ j) :=
  .impI ((horner_succ _ _ _).eqTrans ((qadd_congr (.eqRefl _)
      ((GaussianRationalPowerMinusOne.coefficient_at m (succ j) (Order.lt_succ_of_le Prf.hyp0)).eqTrans
        (RationalArithmetic.select_one _ _ _ (Signum.sg_succ _)))).eqTrans
    ((GaussianReciprocalHorner.qadd_zero_right _ (GaussianRationalHorner.qmul_canonical _ _)).eqTrans
      ((qmul_congr (.impE ih.wk (le_trans (le_succ_self _) Prf.hyp0)) (.eqRefl _)).eqTrans
        (power_succ z j).eqSymm))))

/-- **`X^m` at a point**: the list `1, 0, …, 0` of length `m+1` has the value `z^m`. -/
theorem monomial_value (m z : PTm n) : Γ ⊢[PRAAx] evaluate (monomial m) z ≐ power z m := by
  have all : Γ ⊢[PRAAx] .all (monomialLaw (Syn.shift m) (Syn.shift z) (var 0)) := by
    ipra_qfind (⟨le_QF _ _, trivial⟩) [subst_monomialLaw]
    · exact monomial_law_zero m z
    · exact monomial_law_step (Γ := monomialLaw (Syn.shift m) (Syn.shift z) (var 0) :: Γ.map Fm.shift)
        (Syn.shift m) (Syn.shift z) (var 0) Prf.hyp0
  dsimp only [evaluate]
  ipra_rw [GaussianRationalPowerMinusOne.monomial_length m]
  ipra_elim all at m with [le_refl m] using [monomialLaw]

/-- `(X^m − 1)(z) = z^m − 1`. -/
theorem binomial_value (m z : PTm n) : Γ ⊢[PRAAx] evaluate (binomial m) z ≐ qsub (power z m) qone :=
  (GaussianRationalPowerMinusOne.polynomial_evaluation m z).eqTrans (qsub_congr (monomial_value m z) (.eqRefl _))

/-- `(X − 1)(z) = z − 1`, for an arbitrary (not necessarily reduced) code `z`. -/
theorem linear_value (z : PTm n) : Γ ⊢[PRAAx] evaluate (binomial (succ zero)) z ≐ qsub z qone :=
  (binomial_value _ z).eqTrans ((qsub_congr ((power_succ z zero).eqTrans
    ((qmul_congr (power_zero z) (.eqRefl _)).eqTrans (GaussianRationalFiniteProduct.raw_one_left z)))
      (.eqRefl _)).eqTrans (GaussianRationalSyntheticCoefficientValues.qadd_recode_left z (qnegative qone)))

#print axioms binomial_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicBinomialValue
