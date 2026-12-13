import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableDigit

/-! Adding encoded addresses multiplies monomials when the combined degree fits the radix. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Probability.ProductPower (dg)
open TerminalFillingKronecker (substitutedExponent totalDegree
  digit_of_exponent_sum labelRange subst_labelRange labelPowerSum subst_labelPowerSum)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero canonical)
open GaussianRationalReciprocal (power subst_power power_zero power_canonical)
open GaussianRationalSyntheticDivision (qone qmul_congr qmul_zero_left qmul_zero_right qone_canonical)
open GaussianReciprocalHorner (qmul_one_right qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative power_add)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded product_canonical)
open GaussianRationalProductAlgebra (product_multiply)
open GaussianRationalFiniteSum (sum subst_sum sum_congr_bounded sum_multiply multiply_body_at)
open GaussianRationalFubini (row column rowBody columnBody row_entry column_entry
  rowSumBody columnSumBody row_sum_at column_sum_at rowFirst columnFirst fubini)
open GaussianRationalFiniteProduct (product_zero product_succ)
open GaussianRationalPowerAlgebra (qmul_shuffle)
open TerminalFillingKronecker (labelCounts subst_labelCounts label_counts_total_degree
  label_power_sum_as_substitution label_power_sum_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monomial_product (w T N A B : PTm n)
    (bound : Γ ⊢[PRAAx] le (totalDegree A N + totalDegree B N) T) :
    let e := substitutedExponent A (succ T) N
    let f := substitutedExponent B (succ T) N
    Γ ⊢[PRAAx] monomial w (succ T) N (e+f) ≐
      qmul (monomial w (succ T) N e) (monomial w (succ T) N f) := by
  intro e f
  refine paired_product _ _ _ _ _ _ _ ?_
  dsimp only [e,f]
  ipra_enter [hi] with [bound] using [totalDegree,substitutedExponent,subst_ap2,subst_pairT]
  refine (digit_at _ _ _ _).eqTrans (Prf.eqTrans ?_
    (qmul_congr (digit_at _ _ _ _) (digit_at _ _ _ _)).eqSymm)
  exact (congrAp2 _ (digit_of_exponent_sum _ _ _ _ _ bound hi) (.eqRefl _)).eqTrans
    (power_add _ _ _)

theorem product_of_addresses (w T N A B e f : PTm n)
    (he : Γ ⊢[PRAAx] substitutedExponent A (succ T) N ≐ e)
    (hf : Γ ⊢[PRAAx] substitutedExponent B (succ T) N ≐ f)
    (bound : Γ ⊢[PRAAx] le (totalDegree A N + totalDegree B N) T) :
    Γ ⊢[PRAAx] monomial w (succ T) N (e+f) ≐
      qmul (monomial w (succ T) N e) (monomial w (succ T) N f) :=
  (monomial_congr (congrAdd he hf).eqSymm).eqTrans ((monomial_product _ _ _ _ _ bound).eqTrans
    (qmul_congr (monomial_congr he) (monomial_congr hf)))

#print axioms monomial_product
#print axioms product_of_addresses

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
