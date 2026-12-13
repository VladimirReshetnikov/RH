import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotApply

/-! The sparse substitution gives the same column determinants and
the same expansion over retained fillings on any source vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_filling_value (x Y G C m Q N F r : PTm n) :
    Γ ⊢[PRAAx] fillingValue (linearApply (linearMatrix Y G C m Q N) x m (slotCount Q N)) F r ≐
      fillingValue (assignment (sites x Q N m) Y G C m Q N) F r := by
  ipra_rw [linear_assignment x Y G C m Q N] using [subst_fillingValue]

theorem linear_column_det_product (x Y G C m Q N S V r : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) :
    Γ ⊢[PRAAx] fillingValue (linearApply (linearMatrix Y G C m Q N) x m (slotCount Q N))
      (slotFilling N S V r) r ≐
      qmul (factorProduct G C S V r) (minorProd (sites x Q N m) Y m S V r) :=
  (linear_filling_value _ _ _ _ _ _ _ _ _).eqTrans
    (column_det_product_subst _ _ _ _ _ _ _ _ _ _ layout)

theorem linear_direction_product_expansion (x Y G C m Q N S V r : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (fits : Γ ⊢[PRAAx] fitsSource m V r) :
    Γ ⊢[PRAAx] fillingValue (linearApply (linearMatrix Y G C m Q N) x m (slotCount Q N))
      (slotFilling N S V r) r ≐
      qmul (factorProduct G C S V r) (retainedSum (sites x Q N m) Y m S V r) :=
  (linear_filling_value _ _ _ _ _ _ _ _ _).eqTrans
    (direction_product_expansion _ _ _ _ _ _ _ _ _ _ layout fits)

#print axioms linear_filling_value
#print axioms linear_column_det_product
#print axioms linear_direction_product_expansion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
