import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsCompact

/-! Each retained summand of the nonidentity action uses the selected
left minor indexed by the same row list as the right minor. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalMatrixFiniteSums (scalarData scalarFields subst_scalarData subst_scalarFields scalar_fields_at)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at tupleData
  subst_tupleData subst_choiceData)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalarCellsEqual scalarRowEqual scalar_det_congr)
open TerminalRowMultiplicity (digitRows subst_digitRows)
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at selectionIn subst_selectionIn)
open TerminalFillingProductAction (columnData subst_columnData columnValid subst_columnValid fillingValid
  subst_fillingValid dimension subst_dimension height subst_height fillingProduct filling_action_mul
  fillingRadix subst_fillingRadix actionSummand leftFillingTerm rightFillingTerm separated_read
  retainedFillingCount subst_retainedFillingCount retainedFillingWord subst_retainedFillingWord
  compactActionData subst_compactActionData compact_right_minor_at compact_rows_in_range)
open GaussianRationalBlockSums (selectedBody selected_body_at maskBody mask_zero mask_kept filtered_sum)
open private wordMask retainedTerm word_mask_at retained_at left_at retained_bit_one from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingProductAction

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem compact_left_minor_at (F d i k : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount F d)) (hk : Γ ⊢[PRAAx] lt k d) :
    let m := fillingRadix F d
    let w := retainedFillingWord F d i
    let c := entry F k
    let u := Foundations.RuntimePermutationWords.digit m w k
    Γ ⊢[PRAAx] inst2 (choiceBody leftFillingTerm) k (choiceData m w F) ≐
      scalarDet (minorTable (scalarFields (fstT c) 0) (scalarFields (fstT c) 2)
        (digitRows (dimension c) (height c) u) (dimension c) (height c)) (height c) := by
  intro m w
  have read := choice_body_at (Γ := Γ) leftFillingTerm m w F k
  rw [left_at] at read
  exact read.eqTrans (RationalArithmetic.select_one _ _ _ (retained_bit_one F d i k hi hk))

#print axioms compact_left_minor_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
