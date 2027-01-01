import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIdentityInputs
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIsometry
import IPRADerivations.Foundations.IntervalBranch

/-! # Branching by a final row in each column

An old selector is a prefix of its new selector. Where the height
increases by one, its last entry is the first index outside the old
dimension. This gives a coordinate isometry even when the dimensions
and the choice of columns to extend vary from column to column. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below subst_below of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (entriesEqual subst_entriesEqual)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianFillingAction (extensions inclusion identityInputs subst_inclusion subst_identityInputs
  inclusion_gram identityInputs_unitary)
open GaussianMatrixEnergy (squaredGain squaredGain_right_isometry)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matId)
open SpreadOrthogonalProjector (gram)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at
  increasingFilling subst_increasingFilling increasing_filling_column copiesColumns subst_copiesColumns
  decodedFilling subst_decodedFilling decoded_valid decoded_increasing_filling)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at)
open TerminalFillingProductAction (height subst_height dimension subst_dimension fillingValid
  subst_fillingValid retainedFillingCount subst_retainedFillingCount)
open TerminalRowIncreasing (increasingRows subst_increasingRows increasingFrom increasing_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d P i j k h H m M : PTm n}

/-- Every target column is unchanged in height or gains one box. -/
def branchColumn (a b : PTm n) :=
  le (height a) (height b) ⋏ le (height b) (succ (height a)) ⋏ lt (dimension a) (dimension b)

def branches (A D d : PTm n) := Fm.all (lt (var 0) (Syn.shift d) ⟶
  branchColumn (entry (Syn.shift A) (var 0)) (entry (Syn.shift D) (var 0)))

ipra_subst branchColumn
ipra_subst branches

theorem branch_at (b : Γ ⊢[PRAAx] branches A D d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] branchColumn (entry A k) (entry D k) := by
  ipra_elim b at k with [hk] using [branches,subst_branchColumn,subst_entry]

private def rowBody : PTm 2 :=
  let z := sndT (var 1)
  below (var 0) (fstT z) (entry (fstT (var 1)) (var 0)) (sndT z)

def selector (P h H m : PTm n) := sequence rowBody H (pairT P (pairT h m))

ipra_subst selector

private theorem selector_at (P h m : PTm n) (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] entry (selector P h H m) i ≐ below i h (entry P i) m := by
  ipra_seq hi [rowBody,subst_below,subst_entry]

theorem selector_prefix (P m : PTm n) (lo : Γ ⊢[PRAAx] le h H) (hi : Γ ⊢[PRAAx] lt i h) :
    Γ ⊢[PRAAx] entry (selector P h H m) i ≐ entry P i :=
  (selector_at _ _ _ (lt_of_lt_of_le hi lo)).eqTrans (of_lt _ _ hi)

theorem selector_last (P m : PTm n) (hi : Γ ⊢[PRAAx] lt h H) :
    Γ ⊢[PRAAx] entry (selector P h H m) h ≐ m :=
  (selector_at _ _ _ hi).eqTrans (of_le _ _ (le_refl _))

theorem selector_valid (H : PTm n) (valid : Γ ⊢[PRAAx] selectionIn P h m)
    (room : Γ ⊢[PRAAx] lt m M) : Γ ⊢[PRAAx] selectionIn (selector P h H m) H M := by
  unfold selectionIn
  ipra_enter [hi] with [valid,room] using [subst_selector,subst_entry,subst_selectionIn]
  ipra_scope i sh Δ shifting [P,h,m]
  have read := selector_at P' h' m' hi
  ipra_cases (lt_or_le i h') as [old,new] with [read,valid,room]
  · exact lt_congr (read.eqTrans (of_lt _ _ old)).eqSymm (.eqRefl _)
      (lt_of_lt_of_le (selection_in_at valid old) (le_of_lt room))
  · exact lt_congr (read.eqTrans (of_le _ _ new)).eqSymm (.eqRefl _) room

theorem selector_increasing (valid : Γ ⊢[PRAAx] selectionIn P h m)
    (inc : Γ ⊢[PRAAx] increasingRows P h) (hi : Γ ⊢[PRAAx] le H (succ h)) :
    Γ ⊢[PRAAx] increasingRows (selector P h H m) H := by
  unfold increasingRows increasingFrom
  ipra_enter [hj,hij] with [valid,inc,hi] using [subst_selector,subst_entry,
    subst_selectionIn,subst_increasingRows]
  ipra_scope [j,i] sh Δ shifting [P,h,m]
  have small := lt_of_lt_of_le hij (Order.le_of_lt_succ (lt_of_lt_of_le hj hi))
  have left := (selector_at P' h' m' (lt_of_lt_of_le hij (le_of_lt hj))).eqTrans (of_lt _ _ small)
  have right := selector_at P' h' m' hj
  ipra_cases (lt_or_le j h') as [old,new] with [left,right,valid,inc,small,hij]
  · exact lt_congr left.eqSymm (right.eqTrans (of_lt _ _ old)).eqSymm
      (increasing_at _ _ inc hij old)
  · exact lt_congr left.eqSymm (right.eqTrans (of_le _ _ new)).eqSymm
      (selection_in_at valid small)

private def columnBody : PTm 2 :=
  let a := entry (fstT (var 1)) (var 0)
  let z := sndT (var 1)
  selector (entry (sndT z) (var 0)) (height a) (height (entry (fstT z) (var 0))) (dimension a)

def extend (A D P d : PTm n) := sequence columnBody d (pairT A (pairT D P))

ipra_subst extend

theorem extend_at (A D P : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (extend A D P d) k ≐
      selector (entry P k) (height (entry A k)) (height (entry D k)) (dimension (entry A k)) := by
  ipra_seq hk [columnBody,subst_selector,subst_entry,subst_height,subst_dimension]

theorem extend_prefix (P : PTm n) (b : Γ ⊢[PRAAx] branches A D d)
    (hk : Γ ⊢[PRAAx] lt k d) (hi : Γ ⊢[PRAAx] lt i (height (entry A k))) :
    Γ ⊢[PRAAx] entry (entry (extend A D P d) k) i ≐ entry (entry P k) i :=
  (entry_congr (extend_at A D P hk) (.eqRefl _)).eqTrans
    (selector_prefix _ _ (branch_at b hk).andE₁ hi)

theorem extend_last (P : PTm n) (hk : Γ ⊢[PRAAx] lt k d)
    (more : Γ ⊢[PRAAx] lt (height (entry A k)) (height (entry D k))) :
    Γ ⊢[PRAAx] entry (entry (extend A D P d) k) (height (entry A k)) ≐ dimension (entry A k) :=
  (entry_congr (extend_at A D P hk) (.eqRefl _)).eqTrans (selector_last _ _ more)

theorem extend_valid (b : Γ ⊢[PRAAx] branches A D d)
    (valid : Γ ⊢[PRAAx] diagramRowValid A P d) (inc : Γ ⊢[PRAAx] increasingFilling A P d) :
    Γ ⊢[PRAAx] diagramRowValid D (extend A D P d) d ⋏ increasingFilling D (extend A D P d) d := by
  unfold diagramRowValid increasingFilling
  refine .andI ?_ ?_ <;>
    ipra_enter [hk] with [b,valid,inc] using [subst_branches,subst_diagramRowValid,
      subst_increasingFilling,subst_extend,subst_entry,subst_height,subst_dimension,
      subst_selectionIn,subst_increasingRows] <;>
    ipra_scope k sh Δ shifting [A,D,P]
  · ipra_rw [extend_at A' D' P' hk] using [subst_selectionIn]
    exact selector_valid _ (diagram_row_at _ _ _ _ valid hk) (branch_at b hk).andE₂.andE₂
  · ipra_rw [extend_at A' D' P' hk] using [subst_increasingRows]
    exact selector_increasing (diagram_row_at _ _ _ _ valid hk)
      (increasing_filling_column inc hk) (branch_at b hk).andE₂.andE₁

theorem extend_copies (P : PTm n) (b : Γ ⊢[PRAAx] branches A D d) :
    Γ ⊢[PRAAx] copiesColumns (var 0) zero A d D d P (extend A D P d) := by
  unfold copiesColumns
  ipra_enter [live] with [b] using [subst_branches,subst_extend,subst_height,subst_entry,
    subst_entriesEqual,inst2]
  refine .andI live.andE₁ (.andI (branch_at b live.andE₁).andE₁ ?_)
  unfold entriesEqual
  ipra_enter [hi] with [b,live] using [subst_branches,subst_extend,subst_height,subst_entry]
  exact (extend_prefix _ b live.andE₁ hi).eqSymm

private def embeddedBody : PTm 2 :=
  let A := fstT (var 1)
  let z := sndT (var 1)
  extend A (fstT z) (decodedFilling A (sndT z) (var 0)) (sndT z)

def embedded (A D d : PTm n) :=
  sequence embeddedBody (retainedFillingCount A d) (pairT A (pairT D d))

ipra_subst embedded

theorem embedded_entry (D : PTm n) (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount A d)) :
    Γ ⊢[PRAAx] entry (embedded A D d) i ≐ extend A D (decodedFilling A d i) d := by
  ipra_seq hi [embeddedBody,subst_extend,subst_decodedFilling]

def slot : PTm 2 := var 0

theorem embedded_at (ha : Γ ⊢[PRAAx] fillingValid A d) (b : Γ ⊢[PRAAx] branches A D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount A d)) :
    let Q := entry (embedded A D d) i
    Γ ⊢[PRAAx] diagramRowValid D Q d ⋏ increasingFilling D Q d ⋏
      copiesColumns slot zero A d D d (decodedFilling A d i) Q := by
  dsimp only
  ipra_rw [embedded_entry D hi] using [subst_diagramRowValid,subst_increasingFilling,subst_copiesColumns]
  have both := extend_valid b (decoded_valid A d i ha) (decoded_increasing_filling hi)
  exact .andI both.andE₁ (.andI both.andE₂ (extend_copies _ b))

theorem embedded_extensions (ha : Γ ⊢[PRAAx] fillingValid A d) (b : Γ ⊢[PRAAx] branches A D d) :
    Γ ⊢[PRAAx] extensions (var 0) zero A d D d (embedded A D d) := by
  unfold extensions
  ipra_enter [hi] with [ha,b] using [subst_fillingValid,subst_branches,subst_embedded,
    subst_retainedFillingCount,subst_entry,subst_diagramRowValid,subst_increasingFilling,
    subst_copiesColumns,subst_decodedFilling]
  exact embedded_at ha b hi

def embedding (A D d : PTm n) := inclusion A d D d (embedded A D d) (identityInputs D d)

ipra_subst embedding

theorem embedding_gram (ha : Γ ⊢[PRAAx] fillingValid A d) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (b : Γ ⊢[PRAAx] branches A D d) :
    Γ ⊢[PRAAx] gram (embedding A D d) (retainedFillingCount D d) (retainedFillingCount A d) ≐
      matId (retainedFillingCount A d) :=
  inclusion_gram hd (embedded_extensions ha b) (identityInputs_unitary _ _)

theorem embedding_gain {O R : PTm n} (ha : Γ ⊢[PRAAx] fillingValid A d)
    (hd : Γ ⊢[PRAAx] fillingValid D d) (b : Γ ⊢[PRAAx] branches A D d)
    (hO : Γ ⊢[PRAAx] squaredGain O m (retainedFillingCount D d) R) :
    let r := retainedFillingCount D d
    let s := retainedFillingCount A d
    Γ ⊢[PRAAx] squaredGain (rightMap O (embedding A D d) m r s) m s R :=
  squaredGain_right_isometry (embedding_gram ha hd b) hO

#print axioms subst_branchColumn
#print axioms subst_branches
#print axioms branch_at
#print axioms subst_selector
#print axioms selector_at
#print axioms selector_prefix
#print axioms selector_last
#print axioms selector_valid
#print axioms selector_increasing
#print axioms subst_extend
#print axioms extend_at
#print axioms extend_prefix
#print axioms extend_last
#print axioms extend_valid
#print axioms extend_copies
#print axioms subst_embedded
#print axioms embedded_entry
#print axioms embedded_at
#print axioms embedded_extensions
#print axioms subst_embedding
#print axioms embedding_gram
#print axioms embedding_gain

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
