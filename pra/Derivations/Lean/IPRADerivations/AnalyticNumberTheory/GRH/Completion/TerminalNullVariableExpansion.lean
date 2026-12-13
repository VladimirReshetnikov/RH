import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableFilling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotSpecialization
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorWordsProduct

/-! Evaluate the direction image as a charged sum over the retained Cauchy–Binet choices. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul evaluate)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open MinorSubst

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem image_product (Y G C m Q N S V r z : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) :
    let b := succ (traceHeightSum V r r)
    let x := powerVector b z (volume Q N m)
    Γ ⊢[PRAAx] evaluate (slotImage Y G C m Q N S V r) z ≐
      fillingValue (assignment (sites x Q N m) Y G C m Q N) (slotFilling N S V r) r := by
  intro b x
  exact (slot_image_value _ _ _ _ _ _ _ _ _ _ layout).eqTrans
    (filling_value _ _ _ _ _ (slot_labels Q N S V r layout)
      (le_congr (.eqRefl _) (slot_boxes N S V r) (le_refl _)))

theorem image_expansion (Y G C m Q N S V r z : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    let b := succ (traceHeightSum V r r)
    let x := powerVector b z (volume Q N m)
    Γ ⊢[PRAAx] evaluate (slotImage Y G C m Q N S V r) z ≐
      qmul (factorProduct G C S V r) (retainedSum (sites x Q N m) Y m S V r) :=
  (image_product _ _ _ _ _ _ _ _ _ _ layout).eqTrans
    (direction_product_expansion _ _ _ _ _ _ _ _ _ _ layout fits)

#print axioms image_product
#print axioms image_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
