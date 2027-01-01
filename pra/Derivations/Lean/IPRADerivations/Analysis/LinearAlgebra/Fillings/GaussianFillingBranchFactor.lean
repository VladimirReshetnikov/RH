import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchRoom
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranchTransform

/-! # Branching factors for a list of columns

The same elimination applies whether the column gained a box or kept
its height. Only the new choice of columns and the scalar multiplier
distinguish the two cases. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence)
open GaussianFillingAction (factor initialFilling initialFilling_at)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianScalarDeterminant (subst_scalarDet)
open TerminalFillingDiagramRows (diagramRowValid diagram_row_at)
open TerminalFillingMinorAction (subst_selectionIn subst_minorTable)
open TerminalFillingProductAction (height subst_height dimension subst_dimension)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A D d k P : PTm n}

private def transformBody : PTm 2 :=
  transform (entry (sndT (var 1)) (var 0)) (dimension (entry (fstT (var 1)) (var 0)))

private def selectedBody : PTm 2 :=
  selected (height (entry (fstT (var 1)) (var 0))) (height (entry (sndT (var 1)) (var 0)))

def transformed (A W d : PTm n) := sequence transformBody d (pairT A W)

def newColumns (A D d : PTm n) := sequence selectedBody d (pairT A D)

ipra_subst [transformed,newColumns]

theorem transformed_at (A W : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (transformed A W d) k ≐ transform (entry W k) (dimension (entry A k)) := by
  ipra_seq hk [transformBody,subst_transform,subst_entry,subst_dimension]

theorem newColumns_at (A D : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] entry (newColumns A D d) k ≐ selected (height (entry A k)) (height (entry D k)) := by
  ipra_seq hk [selectedBody,subst_selected,subst_entry,subst_height]

theorem newColumns_valid (b : Γ ⊢[PRAAx] branches A D d) (r : Γ ⊢[PRAAx] room A D d) :
    Γ ⊢[PRAAx] diagramRowValid A (newColumns A D d) d := by
  unfold diagramRowValid
  ipra_enter [hk] with [b,r] using [subst_branches,subst_room,subst_newColumns,subst_entry,
    subst_selectionIn,subst_dimension,subst_height]
  ipra_rw [newColumns_at _ _ hk] using [subst_selectionIn]
  exact selected_in (branch_at b hk).andE₁ (room_at r hk).andE₂

theorem branch_factor (W : PTm n) (b : Γ ⊢[PRAAx] branches A D d)
    (r : Γ ⊢[PRAAx] room A D d) (hp : Γ ⊢[PRAAx] diagramRowValid A P d)
    (hk : Γ ⊢[PRAAx] lt k d) :
    let m := dimension (entry A k)
    let H := height (entry D k)
    Γ ⊢[PRAAx] qmul (clearing (entry W k) m H)
        (factor D W (extend A D P d) (initialFilling D d) k) ≐
      qmul (multiplier (entry W k) m (height (entry A k)) H)
        (factor A (transformed A W d) P (newColumns A D d) k) := by
  dsimp only [factor]
  have h := branch_at b hk
  have fit := room_at r hk
  ipra_rw [extend_at A D P hk,initialFilling_at D hk,transformed_at A W hk,
    newColumns_at A D hk,fit.andE₁] using [subst_minorTable,subst_scalarDet,subst_qmul]
  exact selected_minor _ (diagram_row_at _ _ _ _ hp hk) h.andE₁ h.andE₂.andE₁ fit.andE₂

#print axioms subst_transformed
#print axioms subst_newColumns
#print axioms transformed_at
#print axioms newColumns_at
#print axioms newColumns_valid
#print axioms branch_factor

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
