import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotRow

/-! Specialize the generic coefficient row to the direction matrix.
Its evaluation is the monomial at the same assignment used by the
column determinant identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qadd qzero evaluate subst_evaluate)
open GaussianRationalPolynomialBuffers (zeros added zeros_length added_length zeros_evaluation
  added_evaluation subst_zeros subst_added)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical)
open GaussianRationalMonicReduction (subst_singleton singleton_length singleton_evaluation evaluate_congr)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open GaussianRationalPolynomialProduct (product subst_product product_length product_evaluation)
open GaussianRationalPolynomialPowers (power_length power_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def directionRow (Y G C m Q N b e : PTm n) :=
  linearRow (linearMatrix Y G C m Q N) m (slotCount Q N) b (pw b (volume Q N m)) e
ipra_subst directionRow [subst_linearRow,subst_linearMatrix,subst_slotCount,subst_volume]

theorem direction_row_length (Y G C m Q N b e d : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts b e (slotCount Q N)) (slotCount Q N) ≐ d) :
    Γ ⊢[PRAAx] length (directionRow Y G C m Q N b e) ≐ succ (d * pw b (volume Q N m)) :=
  linear_row_degree _ _ _ _ _ _ _ degree

theorem direction_row_value (Y G C m Q N b e z : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    let x := powerVector b z (volume Q N m)
    Γ ⊢[PRAAx] evaluate (directionRow Y G C m Q N b e) z ≐
      MonomialValue.monomial (assignment (sites x Q N m) Y G C m Q N) b (slotCount Q N) e := by
  intro x
  refine (linear_row_value _ _ _ _ _ _ _ hb (linear_in_range Y G C m Q N)).eqTrans ?_
  ipra_rw [linear_assignment x Y G C m Q N] using [MonomialValue.subst_monomial]

#print axioms direction_row_length
#print axioms direction_row_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
