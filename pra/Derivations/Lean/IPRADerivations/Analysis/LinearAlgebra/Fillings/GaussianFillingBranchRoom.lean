import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchDiagram
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSeed
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingSpecialization
import IPRADerivations.Foundations.SequenceEntries

/-! # Branching with an unused final row

When the block profile has strictly fewer rows than its ambient dimension,
every original column fits even in the lower dimension. Its initial
selector therefore avoids the extra row, independently of the mask. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Combinatorics.Occupancy (transpose_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (packed_vectors_eq_of_entries)
open GaussianFillingAction (columns subst_columns columns_at initialFilling subst_initialFilling initialFilling_at)
open GaussianFillingBlocks (diagram subst_diagram diagram_at height_at dimension_at columnHeight)
open GaussianInitialSelectors (initialRows subst_initialRows)
open GaussianRationalMatrixFiniteSums (scalarData)
open TerminalFillingProductAction (height subst_height dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d k : PTm n}

def room (A D d : PTm n) :=
  let a := entry (Syn.shift A) (var 0)
  let b := entry (Syn.shift D) (var 0)
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    dimension b ≐ succ (dimension a) ⋏ le (height b) (dimension a))

ipra_subst room [subst_dimension,subst_height,subst_entry]

theorem room_at (h : Γ ⊢[PRAAx] room A D d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] dimension (entry D k) ≐ succ (dimension (entry A k)) ⋏
      le (height (entry D k)) (dimension (entry A k)) := by
  ipra_elim h at k with [hk] using [room,subst_dimension,subst_height,subst_entry]

theorem room_diagram (f : PTm 2) (M W z mask : PTm n) {N R : PTm n} (h : Γ ⊢[PRAAx] lt N R) :
    let D := diagram f M W N R z
    Γ ⊢[PRAAx] room (lower D mask (M*W)) D (M*W) := by
  dsimp only [room]
  ipra_enter [hk] with [h] using [subst_diagram,subst_lower,subst_entry,subst_dimension,subst_height]
  ipra_scope k sh Δ shifting [M,W,N,R,z,mask]
  let D := diagram f M' W' N' R' z'
  have r := dimension_at f N' R' z' hk
  have a := (lower_dimension D mask' hk).eqTrans (congrPred r)
  have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ N') h)
  exact .andI (r.eqTrans (pos.eqTrans (congrSucc a.eqSymm)))
    (le_congr (height_at f N' R' z' hk).eqSymm a.eqSymm
      (le_trans (transpose_le _ _ _ _) (Common.le_pred_of_lt h)))

theorem initial_columns (f : PTm 2) (M W N R z : PTm n) :
    let D := diagram f M W N R z
    Γ ⊢[PRAAx] columns D (M*W) ≐ initialFilling D (M*W) := by
  dsimp only
  refine packed_vectors_eq_of_entries (M*W) _ _ ⟨_,_,rfl⟩ ⟨_,_,rfl⟩ ?_
  ipra_enter [hk] using [subst_diagram,subst_columns,subst_initialFilling]
  ipra_scope k sh Δ shifting [W,N,R,z]
  refine (columns_at _ _ _ hk).eqTrans (Prf.eqTrans ?_ (initialFilling_at _ hk).eqSymm)
  ipra_rw [height_at f N' R' z' hk] using [subst_initialRows]
  let h := columnHeight f k W' N' z'
  have data := (congrFst (diagram_at f N' R' z' hk)).eqTrans
    (fst_pair (scalarData zero zero (initialRows h) (initialRows h)) (pairT R' h))
  exact data.sndE.sndE.sndE

#print axioms subst_room
#print axioms room_at
#print axioms room_diagram
#print axioms initial_columns

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
