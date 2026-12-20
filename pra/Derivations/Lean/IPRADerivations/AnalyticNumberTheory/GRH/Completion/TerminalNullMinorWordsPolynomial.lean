import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsValues
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsRanges
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstSpecialization

/-! Kronecker evaluations of both word polynomials. The two bases and evaluation points may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianRationalHorner (qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalFillingPolynomialProduct (fillingPolynomial)
open TerminalFillingTraceLabelCounts (traceHeightSum full_trace_height_sum forwardHeightBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem word_boxes (right : Bool) (N m S V r i : PTm n) :
    Γ ⊢[PRAAx] traceHeightSum (wordFilling right N m S V r i) r r ≐ traceHeightSum V r r := by
  refine (full_trace_height_sum _ _).eqTrans (Prf.eqTrans ?_ (full_trace_height_sum _ _).eqSymm)
  apply sum_congr_bounded forwardHeightBody forwardHeightBody
  ipra_enter [hj] using [subst_wordFilling]
  simp only [forwardHeightBody,inst2,subst_sndT,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact word_height _ _ _ _ _ _ _ _ hj

def wordPolynomial (right : Bool) (b N m S V r i : PTm n) :=
  fillingPolynomial (wordFilling right N m S V r i) b r
ipra_subst wordPolynomial

def powerSites (b z Q N m : PTm n) :=
  sites (powerVector b z (volume Q N m)) Q N m
ipra_subst powerSites

/-- Specializing the left minor alone needs no right evaluation point. -/
theorem left_word_polynomial (b z Q N m S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] leftValue (powerSites b z Q N m) m S V r i ≐
      GaussianRationalHorner.evaluate (wordPolynomial false b N m S V r i) z :=
  (left_word_value (powerVector b z (volume Q N m)) _ _ _ _ _ _ _ layout fits hi).eqTrans
    (power_specialization _ _ _ _ _ (left_word_labels _ _ _ _ _ _ _ layout fits hi))

theorem word_polynomial (b z c w Q N m S V r i : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r)
    (hi : Γ ⊢[PRAAx] lt i (wordCount m V r)) :
    Γ ⊢[PRAAx] inst2 pairedBody i (pairedData (powerSites b z Q N m) (powerSites c w Q m m) m S V r) ≐
      qmul (GaussianRationalHorner.evaluate (wordPolynomial false b N m S V r i) z)
        (GaussianRationalHorner.evaluate (wordPolynomial true c m m S V r i) w) :=
  (word_value _ _ _ _ _ _ _ _ _ layout fits hi).eqTrans (qmul_congr
    (power_specialization _ _ _ _ _ (left_word_labels _ _ _ _ _ _ _ layout fits hi))
    (power_specialization _ _ _ _ _ (right_word_labels _ _ _ _ _ _ _ layout fits hi)))

#print axioms word_boxes
#print axioms left_word_polynomial
#print axioms word_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
