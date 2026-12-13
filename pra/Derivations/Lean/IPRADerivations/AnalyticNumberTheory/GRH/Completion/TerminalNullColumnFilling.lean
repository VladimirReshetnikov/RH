import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnMatrix

/-! Replace each column record by the matrix of direction variables at
its recorded site. The total number of boxes is unchanged. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open SourceCoefficientReductionPivotLayout (columnsLabelRange columnLabelRange columnLabelRangeAt)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum full_trace_height_sum forwardHeightBody)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def columnBody : PTm 2 :=
  let i := var 0
  let x := var 1
  let V := entry (sndT (sndT x)) i
  pairT (slotMatrix (fstT x) (entry (fstT (sndT x)) i) V) (sndT V)

def slotFilling (N S V r : PTm n) :=
  sequence columnBody r (pairT N (pairT S V))
ipra_subst slotFilling

theorem slot_column (N S V r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (slotFilling N S V r) j ≐
      pairT (slotMatrix N (entry S j) (entry V j)) (sndT (entry V j)) := by
  refine (sequence_decode columnBody hj).eqTrans ?_
  ipra_eval [columnBody,subst_slotMatrix,subst_entry]

theorem slot_height (N S V r j : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] sndT (entry (slotFilling N S V r) j) ≐ sndT (entry V j) :=
  (congrSnd (slot_column _ _ _ _ _ hj)).eqTrans (snd_pair _ _)

theorem slot_boxes (N S V r : PTm n) :
    Γ ⊢[PRAAx] traceHeightSum (slotFilling N S V r) r r ≐ traceHeightSum V r r := by
  refine (full_trace_height_sum _ _).eqTrans (Prf.eqTrans ?_ (full_trace_height_sum _ _).eqSymm)
  apply sum_congr_bounded forwardHeightBody forwardHeightBody
  ipra_enter [hj] using [subst_slotFilling]
  simp only [forwardHeightBody,inst2,subst_sndT,subst_entry,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact slot_height _ _ _ _ _ hj

#print axioms slot_column
#print axioms slot_height
#print axioms slot_boxes

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
