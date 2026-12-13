import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteLive

/-! Put all out-of-range zeros on the left, keeping the polynomial evaluation independent of the action matrices. -/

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
open LeanProofs.IPRA.Signum (sg)
open Totatives (sg_lt sg_le)
open GaussianRationalSyntheticDivision (qmul_zero_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paddedLeft (X D s i : PTm n) :=
  RationalArithmetic.select (sg (monus (retainedSize D s) i)) qzero (localLeft X D s i)
ipra_subst paddedLeft [RationalArithmetic.subst_select,sg,subst_ap1]

theorem split_term (X D Z s i : PTm n) :
    Γ ⊢[PRAAx] localTerm X D Z s i ≐ qmul (paddedLeft X D s i) (localRight D Z s i) := by
  ipra_cases (lt_or_le i (retainedSize D s)) as [hi,off]
  · exact (local_live _ _ _ _ _ hi).eqTrans
      (qmul_congr (RationalArithmetic.select_one _ _ _ (sg_lt hi)).eqSymm (.eqRefl _))
  · exact (local_dead _ _ _ _ _ off).eqTrans
      ((qmul_congr (RationalArithmetic.select_zero _ _ _ (sg_le off)) (.eqRefl _)).eqTrans
        (qmul_zero_left _)).eqSymm

def paddedBody : PTm 3 :=
  let t := var 2
  paddedLeft (fstT t) (fstT (sndT t)) (var 0) (var 1)

theorem padded_body_at (X D Z s i : PTm n) :
    Γ ⊢[PRAAx] inst3 paddedBody s i (programData X D Z) ≐ paddedLeft X D s i := by
  ipra_eval [paddedBody,programData,subst_paddedLeft]

def wordWeight (X D Q B w : PTm n) := choiceProduct paddedBody B Q w (programData X D zero)
ipra_subst wordWeight

theorem word_weight (X D Z Q B w : PTm n) :
    Γ ⊢[PRAAx] choiceProduct paddedBody B Q w (programData X D Z) ≐ wordWeight X D Q B w := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] using [subst_choiceData,subst_programData]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry]
  exact (choice_body_at _ _ _ _ _).eqTrans ((padded_body_at _ _ _ _ _).eqTrans
    ((choice_body_at _ _ _ _ _).eqTrans (padded_body_at _ _ _ _ _)).eqSymm)

#print axioms split_term
#print axioms padded_body_at
#print axioms word_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
