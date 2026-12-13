import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteFactors

/-! The selected left product of minors depends only on the action matrices and the retained source ordinal. -/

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

def factor (f : PTm 3) (A d i : PTm n) :=
  choiceProduct f (fillingRadix A d) d (retainedFillingWord A d i) A
ipra_subst factor

def weight (X D d i : PTm n) :=
  factor leftFillingTerm (action X D zero d zero) d i
ipra_subst weight

theorem left_factor (X D b d z i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] factor leftFillingTerm (action X D b d z) d i ≐ weight X D d i := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hj] with [hi] using [subst_choiceData,subst_fillingRadix,subst_retainedFillingWord,
    subst_retainedFillingCount,subst_action]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry]
  exact (left_minor _ _ _ _ _ _ _ hi hj).eqTrans (left_minor _ _ _ _ _ _ _ hi hj).eqSymm

#print axioms left_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
