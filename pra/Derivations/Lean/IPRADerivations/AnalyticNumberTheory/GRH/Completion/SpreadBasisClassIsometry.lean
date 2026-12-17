import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTransitionTable
import IPRADerivations.Analysis.LinearAlgebra.Fillings.RationalFillingIsometry
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalOrthogonalWeights
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInducedIsometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSparseIsometry

/-! # Isometries permuting the classes of one cell

There is one supported block in each column. Its two input lists
are shared with the local tests. The colour factors act on fillings,
while the determinant factors contribute a scalar of square one. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct subst_distinct)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockProjection (offColumn subst_offColumn sparse_isometry sparseIsometries)
open RationalBlockSchur (blk subst_blk)
open RationalDeterminantFamily (orthogonal subst_orthogonal weight subst_weight weight_square scale_gram)
open RationalFillingAction (orthogonalInputs subst_orthogonalInputs action_isometry)
open RationalIndependentColumns (induced_isometry isometry_congr)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalReferenceGram (count subst_count)
open TerminalSourceFamilyTable (familyAt tableSize columns subst_columns subst_tableSize)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open FibreLabel (byColour subst_byColour)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def orthogonalBlock (S q c m N V data : PTm n) :=
  let D := cellDiagram S q c
  let d := columns S
  let k := count D d
  matEq V (transfer S q c (fstT data) (weight (sndT data) m N)) k k ⋏
    orthogonalInputs D (byColour S (fstT data)) d ⋏ orthogonal (sndT data) m N

def classColumn (S q c m N r V tags K j : PTm n) :=
  let k := count (cellDiagram S q c) (columns S)
  let i := entry tags j
  lt i r ⋏ offColumn V k r i j ⋏
    orthogonalBlock S q c m N (blk V i j k) (cell K i j)

def classPermutation (S q c m N r V tags K : PTm n) :=
  distinct tags r ⋏ Fm.all (lt (var 0) (Syn.shift r) ⟶
    classColumn (Syn.shift S) (Syn.shift q) (Syn.shift c) (Syn.shift m) (Syn.shift N)
      (Syn.shift r) (Syn.shift V) (Syn.shift tags) (Syn.shift K) (var 0))

ipra_subst orthogonalBlock [subst_matEq,subst_transfer,subst_weight,subst_count,subst_cellDiagram,
  subst_columns,subst_orthogonalInputs,subst_byColour,subst_orthogonal]
ipra_subst classColumn [subst_entry,subst_offColumn,subst_count,subst_cellDiagram,subst_columns,
  subst_orthogonalBlock,subst_blk,subst_cell]
ipra_subst classPermutation [Syn.shift_subst,Syn.subst_shift,subst_distinct,subst_classColumn]

variable {S q c m N r V tags K data j : PTm n}

theorem class_column_at (h : Γ ⊢[PRAAx] classPermutation S q c m N r V tags K)
    (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] classColumn S q c m N r V tags K j := by
  ipra_elim h.andE₂ at j with [hj] using [subst_classColumn]

variable (hc : Γ ⊢[PRAAx] lt c (tableSize S))
  (ht : Γ ⊢[PRAAx] le one (length (familyAt S q c)))

include hc ht

theorem block_isometric (h : Γ ⊢[PRAAx] orthogonalBlock S q c m N V data) :
    let D := cellDiagram S q c
    let d := columns S
    let k := count D d
    Γ ⊢[PRAAx] matEq (metricGram (metric D d) V k k) (metric D d) k k := by
  intro D d k
  have e := action_isometry D (byColour S (fstT data)) d (occupied_valid S q c hc ht) h.andE₂.andE₁
  have iso := scale_gram (weight_square h.andE₂.andE₂) e
  exact isometry_congr (matEq_refl _ _ _) h.andE₁
    (induced_isometry (transfer_action S q c hc ht _ _) iso)

theorem sum_isometric (h : Γ ⊢[PRAAx] classPermutation S q c m N r V tags K) :
    let H := sumMetric S q c r
    let s := sumWidth S q c r
    Γ ⊢[PRAAx] matEq (metricGram H V s s) H s s := by
  dsimp only
  refine sparse_isometry h.andE₁ ?_
  unfold sparseIsometries
  ipra_enter [hj] with [hc,ht,h] using [subst_tableSize,subst_length,subst_familyAt,
    subst_classPermutation,subst_offColumn,subst_entry,subst_matEq,subst_metricGram,subst_blk,
    subst_count,subst_cellDiagram,subst_columns,subst_metricList]
  ipra_scope j sh Δ shifting [S,q,c,V,tags,K,m,N]
  let D := cellDiagram S' q' c'
  let d := columns S'
  let i := entry tags' j
  have col := class_column_at h hj
  refine .andI col.andE₁ (.andI col.andE₂.andE₁ ?_)
  ipra_rw [metricList_at D d col.andE₁,metricList_at D d hj] using [subst_matEq,subst_metricGram]
  exact block_isometric (m := m') (N := N') (data := cell K' i j)
    (V := blk V' i j (count D d)) hc ht col.andE₂.andE₂

#print axioms block_isometric
#print axioms sum_isometric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
