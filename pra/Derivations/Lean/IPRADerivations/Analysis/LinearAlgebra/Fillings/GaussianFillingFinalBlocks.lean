import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchRoom
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingAdjoint
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFinalBlock

/-! # Block diagonal inputs for a branching pair

The last diagonal entry may vary from one slot to the next.
Taking adjoints or Gram matrices slotwise preserves the blocks. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open GaussianFillingAction (adjoints subst_adjoints adjoints_at grams subst_grams grams_at)
open GaussianFinalBlock (finalBlock subst_finalBlock block_adjoint block_gram)
open GaussianRationalConjugation (point subst_point)
open GaussianRationalHorner (qmul subst_qmul)
open SpreadOrthogonalProjector (subst_gram subst_adjoint)
open TerminalFillingProductAction (dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D F W S k d : PTm n}

def finalBlocks (A F W S d : PTm n) :=
  let atSlot := fun (X : PTm n) => entry (Syn.shift X) (var 0)
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    finalBlock (atSlot F) (atSlot W) (atSlot S) (dimension (atSlot A)))

def conjugates (S d : PTm n) :=
  sequence (point (entry (var 1) (var 0))) d S

def squares (S d : PTm n) :=
  let s : PTm 2 := entry (var 1) (var 0)
  sequence (qmul (point s) s) d S

ipra_subst finalBlocks [subst_finalBlock,subst_entry,subst_dimension]
ipra_subst [conjugates,squares]

theorem finalBlocks_at (h : Γ ⊢[PRAAx] finalBlocks A F W S d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] finalBlock (entry F k) (entry W k) (entry S k) (dimension (entry A k)) := by
  ipra_elim h at k with [hk] using [finalBlocks,subst_finalBlock,subst_entry,subst_dimension]

theorem conjugates_at (S : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (conjugates S d) k ≐ point (entry S k) := by
  ipra_seq hk [subst_point,subst_entry]

theorem squares_at (S : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (squares S d) k ≐ qmul (point (entry S k)) (entry S k) := by
  ipra_seq hk [subst_qmul,subst_point,subst_entry]

theorem finalBlocks_adjoint (r : Γ ⊢[PRAAx] room A D d) (h : Γ ⊢[PRAAx] finalBlocks A F W S d) :
    Γ ⊢[PRAAx] finalBlocks A (adjoints D F d) (adjoints A W d) (conjugates S d) d := by
  dsimp only [finalBlocks]
  ipra_enter [hk] with [r,h] using [subst_room,subst_finalBlocks,subst_entry,subst_dimension,
    subst_adjoints,subst_conjugates,subst_finalBlock]
  ipra_scope k sh Δ shifting [D,A,F,W,S]
  ipra_rw [adjoints_at D' F' hk,adjoints_at A' W' hk,conjugates_at S' hk,(room_at r hk).andE₁]
    using [subst_finalBlock,subst_adjoint]
  exact block_adjoint (finalBlocks_at h hk)

theorem finalBlocks_gram (r : Γ ⊢[PRAAx] room A D d) (h : Γ ⊢[PRAAx] finalBlocks A F W S d) :
    Γ ⊢[PRAAx] finalBlocks A (grams D F d) (grams A W d) (squares S d) d := by
  dsimp only [finalBlocks]
  ipra_enter [hk] with [r,h] using [subst_room,subst_finalBlocks,subst_entry,subst_dimension,
    subst_grams,subst_squares,subst_finalBlock]
  ipra_scope k sh Δ shifting [D,A,F,W,S]
  ipra_rw [grams_at D' F' hk,grams_at A' W' hk,squares_at S' hk,(room_at r hk).andE₁]
    using [subst_finalBlock,subst_gram]
  exact block_gram (finalBlocks_at h hk)

#print axioms subst_finalBlocks
#print axioms subst_conjugates
#print axioms subst_squares
#print axioms finalBlocks_at
#print axioms conjugates_at
#print axioms squares_at
#print axioms finalBlocks_adjoint
#print axioms finalBlocks_gram

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
