import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnLabel

/-! Construct the label matrix of a column. The source record V stores
its target row list in fstT V and its height in sndT V. -/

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

private def slotBody : PTm 2 :=
  let x := var 1
  let u := sndT x
  columnSlot (fstT x) (fstT u) (fstT (sndT u)) (var 0) (sndT (sndT u))

def slotRow (N s h b : PTm n) :=
  sequence slotBody h (pairT N (pairT s (pairT h b)))
ipra_subst slotRow

private def rowBody : PTm 2 :=
  let x := var 1
  let v := sndT (sndT x)
  slotRow (fstT x) (fstT (sndT x)) (sndT v) (entry (fstT v) (var 0))

def slotMatrix (N s V : PTm n) :=
  sequence rowBody (sndT V) (pairT N (pairT s V))
ipra_subst slotMatrix

theorem slot_row_at (N s h b k : PTm n) (hk : Γ ⊢[PRAAx] lt k h) :
    Γ ⊢[PRAAx] entry (slotRow N s h b) k ≐ columnSlot N s h k b := by
  refine (sequence_decode slotBody hk).eqTrans ?_
  ipra_eval [slotBody,subst_columnSlot]

theorem slot_matrix_at (N s V a : PTm n) (ha : Γ ⊢[PRAAx] lt a (sndT V)) :
    Γ ⊢[PRAAx] entry (slotMatrix N s V) a ≐ slotRow N s (sndT V) (entry (fstT V) a) := by
  refine (sequence_decode rowBody ha).eqTrans ?_
  ipra_eval [rowBody,subst_slotRow,subst_entry]

theorem slot_cell (N s V a k : PTm n) (ha : Γ ⊢[PRAAx] lt a (sndT V)) (hk : Γ ⊢[PRAAx] lt k (sndT V)) :
    Γ ⊢[PRAAx] cell (slotMatrix N s V) a k ≐ columnSlot N s (sndT V) k (entry (fstT V) a) :=
  (entry_congr (slot_matrix_at N s V a ha) (.eqRefl _)).eqTrans (slot_row_at _ _ _ _ _ hk)

#print axioms slot_row_at
#print axioms slot_matrix_at
#print axioms slot_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
