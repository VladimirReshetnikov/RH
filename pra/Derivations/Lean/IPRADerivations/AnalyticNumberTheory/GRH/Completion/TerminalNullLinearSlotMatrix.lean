import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotIndex

/-! Each row of the sparse substitution matrix has m entries. A cell
contains a source variable address and its Gaussian coefficient. -/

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
open GaussianRationalFiberVandermonde (table subst_table table_lookup)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearWeight (Y G C m N i a : PTm n) :=
  let s := slotSite N i
  let h := slotHeight N i
  qmul (cell (entry C s) h (slotRow N i))
    (cell (newDirections (entry Y s) (cell G s h) m h) a (slotOrdinal N i))
ipra_subst linearWeight [subst_entry,subst_cell,subst_qmul,subst_newDirections]

def linearCell (Y G C m N i a : PTm n) :=
  pairT (linearIndex N m i a) (linearWeight Y G C m N i a)
ipra_subst linearCell

def linearBody : PTm 3 :=
  let x := fstT (var 2)
  let y := sndT (var 2)
  linearCell (fstT x) (sndT x) (fstT y) (fstT (sndT y)) (sndT (sndT y)) (var 0) (var 1)

def linearMatrix (Y G C m Q N : PTm n) :=
  table linearBody (slotCount Q N) m (pairT (pairT Y G) (pairT C (pairT m N)))
ipra_subst linearMatrix [subst_table,subst_slotCount]

theorem linear_matrix_at (Y G C m Q N i a : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] cell (linearMatrix Y G C m Q N) i a ≐
      pairT (linearIndex N m i a) (linearWeight Y G C m N i a) := by
  refine (table_lookup linearBody _ _ _ _ _ hi ha).eqTrans ?_
  change Γ ⊢[PRAAx] _ ≐ linearCell Y G C m N i a
  ipra_eval [linearBody,subst_linearCell]

theorem linear_source_lt (Y G C m Q N i a : PTm n)
    (hi : Γ ⊢[PRAAx] lt i (slotCount Q N)) (ha : Γ ⊢[PRAAx] lt a m) :
    Γ ⊢[PRAAx] lt (fstT (cell (linearMatrix Y G C m Q N) i a)) (volume Q N m) :=
  lt_congr (linear_matrix_at _ _ _ _ _ _ _ _ hi ha).fstE.eqSymm (.eqRefl _) (linear_index_lt _ _ _ _ _ hi ha)

#print axioms linear_matrix_at
#print axioms linear_source_lt

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
