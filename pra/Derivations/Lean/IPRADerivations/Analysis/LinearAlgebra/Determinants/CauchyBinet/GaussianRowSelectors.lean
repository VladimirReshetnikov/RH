import IPRADerivations.Analysis.LinearAlgebra.Determinants.CauchyBinet.GaussianInitialMinor

/-! # Selecting distinct rows from a labelled matrix

A label is a pair of the global row index and the local column.
Composing two injective row lists preserves distinctness. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianRowSelectors

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct distinctFrom distinct_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalFillingMinorAction (selectionIn selection_in_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def labelRow (E R m r : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ cell (Syn.shift E) (Syn.shift r) (var 0) ≐
    pairT (entry (Syn.shift R) (Syn.shift r)) (var 0))

/-- The source row labels of the chosen prefix are stored in R. Each
label's second component is the prefix column. -/
def pairedPrefix (E R m : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ labelRow (Syn.shift E) (Syn.shift R) (Syn.shift m) (var 0))

ipra_subst labelRow [Syn.subst_shift, Syn.shift_subst, subst_cell, subst_pairT, subst_entry]
ipra_subst pairedPrefix [Syn.subst_shift, Syn.shift_subst, subst_labelRow]

theorem paired_prefix_at (E R m r c : PTm n) (h : Γ ⊢[PRAAx] pairedPrefix E R m)
    (hr : Γ ⊢[PRAAx] lt r m) (hc : Γ ⊢[PRAAx] lt c m) :
    Γ ⊢[PRAAx] cell E r c ≐ pairT (entry R r) c := by
  have row : Γ ⊢[PRAAx] labelRow E R m r := by
    ipra_elim h at r with [hr] using [pairedPrefix,subst_labelRow]
  ipra_elim row at c with [hc] using [labelRow]

theorem source_row_injective (R m i j : PTm n) (h : Γ ⊢[PRAAx] distinct R m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (same : Γ ⊢[PRAAx] entry R i ≐ entry R j) : Γ ⊢[PRAAx] i ≐ j := by
  refine .orE (lt_or_le i j) ?_ ?_
  · exact .botE _ (.impE (distinct_at R m j i h.wk hj.wk Prf.hyp0) same.wk.eqSymm)
  · refine .orE (lt_or_le j i) ?_ (le_antisymm Prf.hyp0 Prf.hyp1)
    exact .botE _ (.impE (distinct_at R m i j h.wk.wk hi.wk.wk Prf.hyp0) same.wk.wk)

private def selectRowsBody : PTm 2 := entry (fstT (var 1)) (entry (sndT (var 1)) (var 0))

/-- Select global labels from one fibre, using actual local row
ordinals. -/
def selectedSourceRows (U S h : PTm n) : PTm n := sequence selectRowsBody h (pairT U S)

ipra_subst selectedSourceRows [subst_sequence, subst_pairT]

theorem selected_source_row_at (U S h r : PTm n) (hr : Γ ⊢[PRAAx] lt r h) :
    Γ ⊢[PRAAx] entry (selectedSourceRows U S h) r ≐ entry U (entry S r) := by
  refine (sequence_decode selectRowsBody hr).eqTrans ?_
  simp only [selectRowsBody, inst2, subst_entry, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  exact entry_congr (fst_pair U S) (entry_congr (snd_pair U S) (.eqRefl r))

/-- Distinct local selectors into an injective original fibre map
give distinct global rows. Range validity alone does not assert
that the local selectors are distinct. -/
theorem selected_source_rows_distinct (U S h m : PTm n)
    (range : Γ ⊢[PRAAx] selectionIn S h m)
    (fibre : Γ ⊢[PRAAx] distinct U m) (selectors : Γ ⊢[PRAAx] distinct S h) :
    Γ ⊢[PRAAx] distinct (selectedSourceRows U S h) h := by
  unfold distinct distinctFrom
  ipra_enter [hi,hj,equal] with [range,fibre,selectors]
  ipra_scope [i,j] sh Δ shifting [U,S,h,m]
  have hj' := lt_of_lt_of_le hj (le_of_lt hi)
  have encoded := (selected_source_row_at U' S' h' i hi).eqSymm.eqTrans
    (equal.eqTrans (selected_source_row_at U' S' h' j hj'))
  exact (distinct_at S' h' i j selectors hi hj).impE (source_row_injective U' m' _ _ fibre
    (selection_in_at range hi) (selection_in_at range hj') encoded)

#print axioms paired_prefix_at
#print axioms source_row_injective
#print axioms selected_source_row_at
#print axioms selected_source_rows_distinct

end LeanProofs.IPRA.Analysis.GaussianRowSelectors
