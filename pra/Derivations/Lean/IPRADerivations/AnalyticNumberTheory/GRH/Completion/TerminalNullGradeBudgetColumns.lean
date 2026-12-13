import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullGradeBudgetWord

/-! The grade of each column read from the actual filling table,
with the permutation position replaced by the column's forward index. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open TerminalFillingKronecker (weightedLabels subst_weightedLabels)
open TerminalJetChain (labelWeight)
open TerminalFillingPolynomialMinor (selectedLabelWord subst_selectedLabelWord)
open GaussianPolynomialDeterminant (wordCode subst_wordCode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (count subst_count)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnBody : PTm 2 :=
  let d := var 1
  let r := fstT d
  let c := fstT (sndT d)
  let v := sndT (sndT d)
  columnPrice (fstT r) (sndT r) (fstT c) (sndT c)
    (entry (fstT v) (var 0)) (entry (sndT v) (var 0))

def columnData (R W I L S V : PTm n) :=
  pairT (pairT R W) (pairT (pairT I L) (pairT S V))
ipra_subst columnData

def total (R W I L S V r : PTm n) :=
  ap2 (sumF columnBody) r (columnData R W I L S V)
ipra_subst total

theorem column_at (R W I L S V j : PTm n) :
    Γ ⊢[PRAAx] inst2 columnBody j (columnData R W I L S V) ≐
      columnPrice R W I L (entry S j) (entry V j) := by
  ipra_eval [columnBody,columnData,subst_columnPrice,subst_entry]

theorem actual_column (Q N R W I L S V r j t : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) (hj : Γ ⊢[PRAAx] lt j r)
    (ht : Γ ⊢[PRAAx] lt t (count (sndT (entry (slotFilling N S V r) j)))) :
    let c := entry (slotFilling N S V r) j
    Γ ⊢[PRAAx] weightedLabels labelWeight
      (selectedLabelWord (fstT c) (sndT c) (wordCode (sndT c) t) (sndT c))
      (grades Q N R W I L) (sndT c) ≐ inst2 columnBody j (columnData R W I L S V) := by
  intro c
  change Γ ⊢[PRAAx] lt t (count (sndT c)) at ht
  have hr : Γ ⊢[PRAAx] slotRecord Q N (entry S j) (entry V j) := by
    ipra_elim layout at j with [hj] using [slotLayout,subst_slotRecord,subst_entry]
  have h : Γ ⊢[PRAAx] sndT c ≐ sndT (entry V j) := slot_height _ _ _ _ _ hj
  have f : Γ ⊢[PRAAx] fstT c ≐ slotMatrix N (entry S j) (entry V j) :=
    (slot_column _ _ _ _ _ hj).fstE
  ipra_rw [h] at ht using [subst_count]
  ipra_rw [f,h] using [subst_weightedLabels,subst_selectedLabelWord,subst_wordCode]
  exact (retained_price _ _ _ _ _ _ _ _ _ hr ht).eqTrans (column_at _ _ _ _ _ _ _).eqSymm

#print axioms column_at
#print axioms actual_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.GradeBudget
