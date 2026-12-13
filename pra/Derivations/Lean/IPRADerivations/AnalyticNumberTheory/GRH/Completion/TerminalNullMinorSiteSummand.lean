import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteLeft
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteRight

/-! The right factor is evaluated on the increasing polynomial at exactly the source ordinal. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalTupleExpansion (choiceBody choiceProduct subst_choiceProduct subst_choiceData)
open GaussianRationalFiniteProduct (product_congr_bounded)
open TerminalFillingProductAction (fillingValid subst_fillingValid retainedFillingCount
  subst_retainedFillingCount retainedFillingWord subst_retainedFillingWord fillingRadix subst_fillingRadix
  leftFillingTerm rightFillingTerm compactActionData subst_compactActionData)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem right_factor (X D b d z i : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] factor rightFillingTerm (action X D b d z) d i ≐
      TerminalFillingPolynomialProduct.fillingValue (entry (increasingPolynomials D d) i) b d z := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hd,hi] using [subst_choiceData,subst_fillingRadix,subst_retainedFillingWord,
    subst_retainedFillingCount,subst_action,subst_fillingValid,subst_entry,
    subst_increasingPolynomials,subst_pairT]
  rw [← GaussianRationalTupleExpansion.choice_entry]
  exact (right_minor _ _ _ _ _ _ _ hi hj).eqTrans (right_specialization _ _ _ _ _ _ hd hi hj)

theorem summand (X D b d z i : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] inst2 MinorSubst.compactBody i (compactActionData (action X D b d z) d) ≐
      qmul (weight X D d i)
        (TerminalFillingPolynomialProduct.fillingValue (entry (increasingPolynomials D d) i) b d z) :=
  (MinorSubst.compact_read _ _ _).eqTrans
    (qmul_congr (left_factor _ _ _ _ _ _ hi) (right_factor _ _ _ _ _ _ hd hi))

#print axioms right_factor
#print axioms summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
