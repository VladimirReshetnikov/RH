import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotEvaluation

/-! Use the sparse address bound for the actual direction matrix, so
the assembled row polynomial reads the specialized determinant assignment. -/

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
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qadd qzero evaluate subst_evaluate)
open GaussianRationalPolynomialBuffers (zeros added zeros_length added_length zeros_evaluation
  added_evaluation subst_zeros subst_added)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalFiniteSum (subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_polynomial_value (Y G C m Q N i b z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) (hb : Γ ⊢[PRAAx] le one b) :
    let M := linearMatrix Y G C m Q N
    let U := volume Q N m
    Γ ⊢[PRAAx] evaluate (linearPolynomial M m i b (pw b U)) z ≐
      linearForm M (powerVector b z U) m i := by
  intro M U
  refine linear_buffer_value M m i b U z hb ?_
  unfold M U
  ipra_enter [ha] with [hi] using [subst_slotCount,subst_volume,subst_linearMatrix,subst_cell]
  exact linear_source_lt _ _ _ _ _ _ _ _ hi ha

theorem linear_polynomial_slot (Y G C m Q N i b z : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) (hb : Γ ⊢[PRAAx] le one b) :
    let M := linearMatrix Y G C m Q N
    let U := volume Q N m
    Γ ⊢[PRAAx] evaluate (linearPolynomial M m i b (pw b U)) z ≐
      entry (assignment (sites (powerVector b z U) Q N m) Y G C m Q N) i :=
  (linear_polynomial_value _ _ _ _ _ _ _ _ _ hi hb).eqTrans (linear_form_at _ _ _ _ _ _ _ _ hi)

#print axioms linear_polynomial_value
#print axioms linear_polynomial_slot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
