import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableMultiply

/-! A single radix power selects its own variable, with all other powers equal to one. -/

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
open GaussianRationalProductAlgebra (product_one_of_terms oneTerms)
open GaussianRationalFiniteProduct (product_split product_index_congr offset_at raw_one_left)
open GaussianTranslatedNonconstant (recode subst_recode)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_right)
open HeckeColengthMonicUnitReading (power_digit)
open GaussianRationalReciprocal (power_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem monomial_zero (w b N : PTm n) :
    Γ ⊢[PRAAx] monomial w b N zero ≐ qone := by
  apply product_one_of_terms
  unfold oneTerms
  ipra_enter [_hi] using [subst_pairT]
  refine (digit_at _ _ _ _).eqTrans ?_
  exact (congrAp2 _ ((congrAp2 remF (quo_zero _) (.eqRefl _)).eqTrans (rem_zero _))
    (.eqRefl _)).eqTrans (power_zero _)

theorem inactive (w b i a : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (ne : Γ ⊢[PRAAx] neg (i ≐ a)) :
    Γ ⊢[PRAAx] inst2 digitBody i (pairT w (pairT b (pw b a))) ≐ qone :=
  (digit_at _ _ _ _).eqTrans ((congrAp2 _ ((power_digit b a i hb).eqTrans
    (eqb_of_ne ne)) (.eqRefl _)).eqTrans (power_zero _))

theorem active (w b a : PTm n) (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] inst2 digitBody a (pairT w (pairT b (pw b a))) ≐ recode (entry w a) :=
  (digit_at _ _ _ _).eqTrans ((congrAp2 _ ((power_digit b a a hb).eqTrans
    (eqb_of_eq (.eqRefl _))) (.eqRefl _)).eqTrans ((power_succ _ zero).eqTrans
      ((qmul_congr (power_zero _) (.eqRefl _)).eqTrans (raw_one_left _))))

#print axioms monomial_zero
#print axioms inactive
#print axioms active

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
