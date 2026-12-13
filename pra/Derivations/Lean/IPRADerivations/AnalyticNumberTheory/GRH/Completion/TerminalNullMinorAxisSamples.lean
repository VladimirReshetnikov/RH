import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisRight

/-! Evaluate both native filling tables with the actual retained count of the source diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open MinorSubst (powerSites subst_powerSites minorProd subst_minorProd wordCount subst_wordCount
  family subst_family)
open MinorSite (siteValues subst_siteValues)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingPaddedCoefficients (fillingGrid subst_fillingGrid filling_grid_at)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount fillingValid subst_fillingValid)
open MinorSubst (leftValue wordPolynomial family_polynomial power_specialization left_word_labels left_word_value)
open GaussianRationalMonicReduction (evaluate_congr)
open TerminalFillingPolynomialProduct (filling_polynomial_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def leftSamples (D b N m S V r H : PTm n) :=
  fillingGrid (MinorSubst.family false N m S V r) b r (retainedFillingCount D r) H
ipra_subst leftSamples

def rightSamples (D c r K : PTm n) :=
  fillingGrid (increasingPolynomials D r) c r (retainedFillingCount D r) K
ipra_subst rightSamples

theorem left_at (D E b Q N m S V r H z i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r) (hd : Γ ⊢[PRAAx] fillingValid D r)
    (hz : Γ ⊢[PRAAx] lt z (succ H)) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D r)) :
    Γ ⊢[PRAAx] leftValue (powerSites b (gridPoint z) Q N m) m S V r i ≐
      cell (leftSamples D b N m S V r H) i z := by
  have hm := fits _ _ _ _ _ _ h hd
  have ki := lt_congr (.eqRefl i) (count_match _ _ _ _ _ _ h) hi
  refine (left_word_value _ _ _ _ _ _ _ _ layout hm ki).eqTrans ?_
  refine (power_specialization _ _ _ _ _ (left_word_labels _ _ _ _ _ _ _ layout hm ki)).eqTrans ?_
  refine Prf.eqSymm ((filling_grid_at _ _ _ _ _ _ _ hi hz).eqTrans ?_)
  exact (filling_polynomial_value _ _ _ _).eqSymm.eqTrans
    (evaluate_congr (family_polynomial false _ _ _ _ _ _ _ ki) (.eqRefl _))

theorem right_at (D E c Q N m S V r K w i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (h : Γ ⊢[PRAAx] matchesDiagram D E m S V r) (hd : Γ ⊢[PRAAx] fillingValid D r)
    (hw : Γ ⊢[PRAAx] lt w (succ K)) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D r)) :
    Γ ⊢[PRAAx] MinorSubst.rightValue (siteValues E c m Q (gridPoint w)) m S V r i ≐
      cell (rightSamples D c r K) i w :=
  (match_right _ _ _ _ _ _ _ _ _ _ _ layout h hd
    (lt_congr (.eqRefl _) (count_match _ _ _ _ _ _ h) hi)).eqTrans (filling_grid_at _ _ _ _ _ _ _ hi hw).eqSymm

#print axioms left_at
#print axioms right_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
