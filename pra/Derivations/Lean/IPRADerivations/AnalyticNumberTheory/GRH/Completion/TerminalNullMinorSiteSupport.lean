import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSitePadding

/-! Only valid straightening words can contribute, before specializing the source polynomials. -/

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

theorem bad_weight (X D Q B w s : PTm n) (hs : Γ ⊢[PRAAx] lt s Q)
    (off : Γ ⊢[PRAAx] le (retainedSize D s) (digit B w s)) :
    Γ ⊢[PRAAx] wordWeight X D Q B w ≐ qzero :=
  product_zero_at _ _ _ _ hs ((choice_body_at _ _ _ _ _).eqTrans
    ((padded_body_at _ _ _ _ _).eqTrans (RationalArithmetic.select_zero _ _ _ (sg_le off))))

theorem weight_fits (X D Q B w : PTm n) (live : Γ ⊢[PRAAx] neg (wordWeight X D Q B w ≐ qzero)) :
    Γ ⊢[PRAAx] retainedFits Q B D w := by
  unfold retainedFits
  ipra_enter [hs] with [live] using [subst_wordWeight,subst_qzero,subst_digit,subst_retainedSize]
  ipra_scope s sh Δ shifting [X,D,Q,B,w]
  ipra_cases (lt_or_le (digit B' w' s) (retainedSize D' s)) as [yes,no] with [live,hs]
  · exact yes
  · exact .botE _ (.impE live (bad_weight _ _ _ _ _ _ hs no))

theorem weight_live (X D Q B w : PTm n) (fit : Γ ⊢[PRAAx] retainedFits Q B D w) :
    Γ ⊢[PRAAx] wordWeight X D Q B w ≐ choiceProduct leftBody B Q w (programData X D zero) := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] with [fit] using [subst_retainedFits,subst_programData,subst_choiceData]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry]
  refine (choice_body_at _ _ _ _ _).eqTrans ((padded_body_at _ _ _ _ _).eqTrans ?_)
  exact (RationalArithmetic.select_one _ _ _ (sg_lt (retained_digit _ _ _ _ _ fit hs))).eqTrans
    ((choice_body_at _ _ _ _ _).eqTrans (left_body_at _ _ _ _ _)).eqSymm

#print axioms bad_weight
#print axioms weight_fits
#print axioms weight_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
