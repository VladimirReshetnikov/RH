import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableUnit

/-! A radix power evaluates to the variable at its indicated position, in canonical form. -/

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

theorem inactive_prefix (w b a : PTm n) (hb : Γ ⊢[PRAAx] le two b) :
    Γ ⊢[PRAAx] monomial w b a (pw b a) ≐ qone := by
  apply product_one_of_terms
  unfold oneTerms
  ipra_enter [hi] with [hb] using [subst_pairT]
  exact inactive _ _ _ _ hb (Common.ne_of_lt hi)

theorem monomial_at (w b a N : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (ha : Γ ⊢[PRAAx] lt a N) :
    Γ ⊢[PRAAx] monomial w b N (pw b a) ≐ recode (entry w a) := by
  let x := pairT w (pairT b (pw b a))
  have upto := (product_succ (Γ := Γ) digitBody a x).eqTrans
    ((qmul_congr (inactive_prefix w b a hb) (active w b a hb)).eqTrans
      ((qmul_recode_right _ _).eqTrans (raw_one_left _)))
  refine (product_index_congr digitBody (eq_add_of_le ha) (.eqRefl x)).eqTrans
    ((product_split _ _ _ _).eqTrans ?_)
  refine Prf.eqTrans ?_ ((qmul_one_right _ (product_canonical _ _ _)).eqTrans upto)
  refine qmul_congr (.eqRefl _) (product_one_of_terms _ _ _ ?_)
  unfold oneTerms
  dsimp only [x]
  ipra_enter [_hi] with [hb] using [subst_pairT]
  refine (offset_at _ _ _ _).eqTrans (inactive _ _ _ _ hb (.impI ?_))
  exact lt_irrefl _ _ (le_congr (.eqRefl _) Prf.hyp0 (le_add_right _ _))

#print axioms inactive_prefix
#print axioms monomial_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
