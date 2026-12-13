import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingProductAction

/-! Filter the general filling action by the same retained word list
as the identity action. Rejected columns make the left product zero. -/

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

theorem rejected_action (F d m u : PTm n)
    (h : Γ ⊢[PRAAx] inst2 wordMask u (GaussianRationalTupleExpansion.tupleData m d F) ≐ zero) :
    Γ ⊢[PRAAx] inst2 actionSummand u (GaussianRationalTupleExpansion.tupleData m d F) ≐ qzero := by
  let x := choiceData m u F
  let c := Search.mu (choiceBody retainedTerm) d x
  have off := Foundations.BoundedReflection.all_fail (choiceBody retainedTerm)
    ((word_mask_at F d m u).eqSymm.eqTrans h)
  have bit := (choice_body_at (Γ := Γ) retainedTerm m u F c).eqSymm.eqTrans off.andE₂
  rw [retained_at] at bit
  have read := choice_body_at (Γ := Γ) leftFillingTerm m u F c
  rw [left_at] at read
  have z := GaussianRationalProductAlgebra.product_zero_at (choiceBody leftFillingTerm) d c x
    off.andE₁ (read.eqTrans (RationalArithmetic.select_zero _ _ _ bit))
  exact (separated_read _ _ _ _).eqTrans
    ((qmul_congr z (.eqRefl _)).eqTrans (qmul_zero_left _))

def compactBody : PTm 2 := selectedBody wordMask actionSummand

def compactSum (F d : PTm n) :=
  GaussianRationalFiniteSum.sum compactBody (retainedFillingCount F d) (compactActionData F d)
ipra_subst compactSum [GaussianRationalFiniteSum.subst_sum]

theorem compact_read (F d i : PTm n) :
    let m := fillingRadix F d
    let w := retainedFillingWord F d i
    Γ ⊢[PRAAx] inst2 compactBody i (compactActionData F d) ≐
      qmul (choiceProduct leftFillingTerm m d w F) (choiceProduct rightFillingTerm m d w F) := by
  intro m w
  let p := GaussianRationalTupleExpansion.tupleData m d F
  exact (selected_body_at wordMask actionSummand (pw m d) p p i).eqTrans (separated_read F d m w)

theorem compact_action (F d : PTm n) (valid : Γ ⊢[PRAAx] fillingValid F d) :
    Γ ⊢[PRAAx] TerminalFillingProductAction.fillingProduct F d ≐ compactSum F d := by
  let m := fillingRadix F d
  let p := GaussianRationalTupleExpansion.tupleData m d F
  refine (filling_action_mul F d valid).eqTrans (Prf.eqTrans ?_
    (filtered_sum wordMask actionSummand (pw m d) p p).eqSymm)
  unfold p m
  refine GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_
  ipra_enter [_hu] using [GaussianRationalTupleExpansion.subst_tupleData,subst_pairT,subst_fillingRadix]
  rw [← GaussianRationalBlockSums.mask_entry]
  ipra_scope u sh Δ shifting [F,d]
  let x := GaussianRationalTupleExpansion.tupleData (fillingRadix F' d') d' F'
  ipra_cases (eq_or_ne (inst2 wordMask u x) zero) as [no,yes]
  · exact (rejected_action _ _ _ _ no).eqTrans (mask_zero wordMask actionSummand x x u no).eqSymm
  · exact (mask_kept wordMask actionSummand x x u yes).eqSymm

#print axioms rejected_action
#print axioms compact_read
#print axioms compact_action

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
