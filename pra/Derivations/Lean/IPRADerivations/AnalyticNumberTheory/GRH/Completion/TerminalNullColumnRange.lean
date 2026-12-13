import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnFilling

/-! The true row and height bounds imply a uniform cubic bound on the
variable labels of the direction filling, even with repeated columns. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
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
open TerminalFillingKronecker (labelRange subst_labelRange)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slotRecord (Q N s V : PTm n) :=
  lt s Q ⋏ lt (sndT V) N ⋏ labelRange (fstT V) (sndT V) N
ipra_subst slotRecord [subst_labelRange]

def slotLayout (Q N S V r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ slotRecord (Syn.shift Q) (Syn.shift N)
    (entry (Syn.shift S) (var 0)) (entry (Syn.shift V) (var 0)))
ipra_subst slotLayout [Syn.subst_shift,Syn.shift_subst]

theorem slot_label (Q N S V r j a k : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (hj : Γ ⊢[PRAAx] lt j r)
    (ha : Γ ⊢[PRAAx] lt a (sndT (entry (slotFilling N S V r) j)))
    (hk : Γ ⊢[PRAAx] lt k (sndT (entry (slotFilling N S V r) j))) :
    Γ ⊢[PRAAx] lt (cell (fstT (entry (slotFilling N S V r) j)) a k) (slotCount Q N) := by
  have col : Γ ⊢[PRAAx] slotRecord Q N (entry S j) (entry V j) := by
    ipra_elim layout at j with [hj] using [slotLayout,subst_slotRecord,subst_entry]
  have height := slot_height N S V r j hj
  have x := lt_congr (.eqRefl _) height ha
  have y := lt_congr (.eqRefl _) height hk
  have row : Γ ⊢[PRAAx] lt (entry (fstT (entry V j)) a) N := by
    ipra_elim col.andE₂.andE₂ at a with [x] using [labelRange,subst_entry]
  have matrix := (congrFst (slot_column N S V r j hj)).eqTrans (fst_pair _ _)
  ipra_rw [matrix,slot_cell N (entry S j) (entry V j) a k x y] using [subst_cell]
  exact column_slot_lt _ _ _ _ _ _ col.andE₁ col.andE₂.andE₁ y row

theorem slot_labels (Q N S V r : PTm n) (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) :
    Γ ⊢[PRAAx] columnsLabelRange (slotFilling N S V r) r (slotCount Q N) := by
  unfold columnsLabelRange columnLabelRange columnLabelRangeAt
  ipra_enter [hj,ha,hk] with [layout] using [subst_slotLayout,subst_slotFilling,subst_slotCount]
  exact slot_label _ _ _ _ _ (var 2) (var 1) (var 0) layout hj ha hk

#print axioms slot_label
#print axioms slot_labels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
