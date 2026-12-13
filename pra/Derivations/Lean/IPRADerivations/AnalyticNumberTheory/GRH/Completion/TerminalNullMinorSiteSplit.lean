import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSitePadding
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSitePolynomial

/-! Every summand, including padding, is a coefficient independent of the right-hand points times the retained polynomial product. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalFubini (row row_entry row_sum_at)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)
open TerminalFillingProductAction (fillingValid subst_fillingValid subst_compactActionData subst_retainedFillingCount)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalTupleExpansion (rowProduct tupleSum expansion_total)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at subst_choiceData
  tupleBody tupleData tuple_body_at subst_tupleData subst_choiceProduct)
open GaussianRationalProductAlgebra (multiplyBody product_multiply product_zero_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem split_digit (X D Z B w s : PTm n) :
    let p := choiceData B w (programData X D Z)
    Γ ⊢[PRAAx] inst2 (choiceBody termBody) s p ≐ qmul (inst2 (choiceBody paddedBody) s p)
      (inst2 (choiceBody rightBody) s p) :=
  (choice_body_at _ _ _ _ _).eqTrans ((term_body_at _ _ _ _ _).eqTrans
    ((split_term _ _ _ _ _).eqTrans (qmul_congr
      ((choice_body_at _ _ _ _ _).eqTrans (padded_body_at _ _ _ _ _)).eqSymm
      ((choice_body_at _ _ _ _ _).eqTrans (right_body_at _ _ _ _ _)).eqSymm)))

theorem split_word (X D Z Q B w : PTm n) :
    Γ ⊢[PRAAx] inst2 (GaussianRationalTupleExpansion.tupleBody termBody) w
      (GaussianRationalTupleExpansion.tupleData B Q (programData X D Z)) ≐
      qmul (wordWeight X D Q B w) (wordValue D Z Q B w) := by
  refine (GaussianRationalTupleExpansion.tuple_body_at _ _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ ((product_multiply (choiceBody paddedBody) (choiceBody rightBody) Q
    (choiceData B w (programData X D Z))).eqTrans
    (qmul_congr (word_weight _ _ _ _ _ _) (word_value _ _ _ _ _ _)))
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] using [subst_programData,subst_choiceData]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry,
    ← GaussianRationalTupleExpansion.choice_entry]
  exact split_digit _ _ _ _ _ _

#print axioms split_digit
#print axioms split_word

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
