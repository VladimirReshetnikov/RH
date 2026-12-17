import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisClassIsometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSparseAction

/-! # Compute the generator from the class tags and the small matrices

For each source class read only the data at its destination. The
corresponding marked transfer is the unique designated block in the
column. All other entries of the generator are computed as zero. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence sequence_decode)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (distinct subst_distinct)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockProjection (sparseAction subst_sparseAction sparse_block sparse_off)
open RationalBlockSchur (blk)
open RationalDeterminantFamily (orthogonal subst_orthogonal weight subst_weight)
open RationalFillingAction (orthogonalInputs subst_orthogonalInputs)
open RationalMatrixAlgebra
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalReferenceGram (count subst_count)
open TerminalSourceFamilyTable (columns subst_columns)
open FibreLabel (byColour subst_byColour)
open private listData from IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisTwistedLists

variable {n : ℕ} {Γ : List (Fm PTm n)}

def transferAt (S q c m N tags K j : PTm n) :=
  let a := cell K (entry tags j) j
  transfer S q c (fstT a) (weight (sndT a) m N)

ipra_subst transferAt [subst_cell,subst_entry,subst_transfer,subst_weight]

private def transferBody : PTm 2 :=
  let s := fstT (var 1)
  let a := fstT (sndT (var 1))
  let b := sndT (sndT (var 1))
  transferAt (fstT s) (fstT (sndT s)) (sndT (sndT s))
    (fstT b) (sndT b) (fstT a) (sndT a) (var 0)

def transferList (S q c m N r tags K : PTm n) :=
  sequence transferBody r (listData S q c tags K m N)

def generator (S q c m N r tags K : PTm n) :=
  sparseAction tags (transferList S q c m N r tags K) (count (cellDiagram S q c) (columns S)) r

def validMove (S q c m N r tags K j : PTm n) :=
  let i := entry tags j
  let a := cell K i j
  lt i r ⋏ orthogonalInputs (cellDiagram S q c) (byColour S (fstT a)) (columns S) ⋏
    orthogonal (sndT a) m N

def validGenerator (S q c m N r tags K : PTm n) :=
  distinct tags r ⋏ Fm.all (lt (var 0) (Syn.shift r) ⟶
    validMove (Syn.shift S) (Syn.shift q) (Syn.shift c) (Syn.shift m) (Syn.shift N)
      (Syn.shift r) (Syn.shift tags) (Syn.shift K) (var 0))

ipra_subst transferList
ipra_subst generator [subst_sparseAction,subst_transferList,subst_count,subst_cellDiagram,subst_columns]
ipra_subst validMove [subst_entry,subst_cell,subst_orthogonalInputs,subst_orthogonal,subst_byColour,
  subst_cellDiagram,subst_columns]
ipra_subst validGenerator [Syn.shift_subst,Syn.subst_shift,subst_distinct,subst_validMove]

variable {S q c m N r tags K j : PTm n}

theorem transfer_list_at (S q c m N tags K : PTm n) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] entry (transferList S q c m N r tags K) j ≐ transferAt S q c m N tags K j := by
  refine (sequence_decode transferBody hj).eqTrans ?_
  ipra_eval [transferBody,listData,subst_transferAt]

theorem generator_column (hj : Γ ⊢[PRAAx] lt j r)
    (h : Γ ⊢[PRAAx] validMove S q c m N r tags K j) :
    Γ ⊢[PRAAx] classColumn S q c m N r (generator S q c m N r tags K) tags K j := by
  let F := transferList S q c m N r tags K
  let k := count (cellDiagram S q c) (columns S)
  have main := sparse_block tags F k h.andE₁ hj (.eqRefl _)
  have e := transfer_list_at S q c m N tags K hj
  exact .andI h.andE₁ (.andI (sparse_off tags F k hj)
    (.andI (matEq_congr (.eqRefl _) e (.eqRefl _) (.eqRefl _) main) h.andE₂))

theorem generator_permutation (h : Γ ⊢[PRAAx] validGenerator S q c m N r tags K) :
    Γ ⊢[PRAAx] classPermutation S q c m N r (generator S q c m N r tags K) tags K := by
  refine .andI h.andE₁ ?_
  ipra_enter [hj] using [subst_classColumn,subst_generator]
  exact generator_column hj (h.andE₂.allOpen.wk.impE hj)

#print axioms transfer_list_at
#print axioms generator_permutation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadColumnBasis
