import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBufferValues
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagCommute
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGrid

/-! # The grouped action on a full interpolation grid

Read a column of the power grid as a flag sample, act on its labels,
and express the result using the transformed monomial column.
The buffer may exceed every individual polynomial horizon. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 25000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianPowerColumn (powerColumn)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same row subst_same chain pre post flip)
open SpreadOrthogonalProjector (adjoint)
open TerminalDiagramRadix (diagramRadix subst_diagramRadix)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y H : PTm n} {g : PTm 2}

theorem buffer_action (A j : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (size : Γ ⊢[PRAAx] le (flagDegree (labelled g D E d M y) d) H) :
    let L := labelled g D E d M y
    let r := retainedFillingCount D d
    let B := flagBuffer L d H
    let U := operator D (byGroup g A d y) d
    let b := diagramRadix L d
    let X := powerColumn (naturalPoint j) (succ H)
    let Y := monomialColumn (gridImage E A M b j) b (coordinateCount E M) (succ H)
    Γ ⊢[PRAAx] same (rightMap U (rightMap B X r (succ H) one) r r one)
      (rightMap B Y r (succ H) one) r one := by
  intro L r B U b X Y
  have e := labelled_action A (gridPoint E M b j) hd c h
  ipra_rw [labelled_count g D E d M y] at e using [subst_same,subst_rightMap]
  exact ipra_chain chain with flip [
    pre U r (flip (labelled_power_in_buffer (naturalPoint j) hd c h size)),
    ← post (samples L (gridPoint E M b j) d) one (labelled_same_operator g D E d M y _),
    e,labelled_in_buffer _ hd c h size]

theorem grid_action (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (size : Γ ⊢[PRAAx] le (flagDegree (labelled g D E d M y) d) H) :
    let L := labelled g D E d M y
    let r := retainedFillingCount D d
    let m := succ H
    let B := flagBuffer L d H
    let U := operator D (byGroup g A d y) d
    let Z := grid E A M (diagramRadix L d) m
    Γ ⊢[PRAAx] same (rightMap U (rightMap B (GaussianVandermondeSolve.matrix m) r m m) r r m)
      (rightMap B Z r m m) r m := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [hd,c,h,size] using [subst_covers,subst_assignedDimensions,
    subst_fillingValid,subst_cell,subst_labelled,subst_retainedFillingCount,subst_rightMap,
    subst_operator,subst_byGroup,subst_flagBuffer,subst_flagDegree,subst_diagramRadix,
    GaussianVandermondeSolve.subst_matrix,subst_grid]
  exact GaussianMatrixColumn.compare hi
    (GaussianMatrixColumn.product _ _ hj (GaussianMatrixColumn.product _ _ hj (original_column hj)))
    (GaussianMatrixColumn.product _ _ hj (grid_column _ _ _ _ hj)) (buffer_action _ _ hd c h size)

theorem adjoint_grid_action (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (size : Γ ⊢[PRAAx] le (flagDegree (labelled g D E d M y) d) H) :
    let L := labelled g D E d M y
    let r := retainedFillingCount D d
    let m := succ H
    let B := flagBuffer L d H
    let U := operator D (byGroup g A d y) d
    let Z := grid E (adjoints E A M) M (diagramRadix L d) m
    Γ ⊢[PRAAx] same (rightMap (adjoint U r r)
      (rightMap B (GaussianVandermondeSolve.matrix m) r m m) r r m) (rightMap B Z r m m) r m := by
  dsimp only
  ipra_rw [grouped_adjoint A hd c h] using [subst_same,subst_rightMap]
  exact grid_action _ hd c h size

#print axioms buffer_action
#print axioms grid_action
#print axioms adjoint_grid_action

end LeanProofs.IPRA.Analysis.GaussianFillingAction
