import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagFock
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagBufferLattice
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGridAction
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGridPairing

/-! # The factorial Gram operator commutes with grouped actions

Use a single width large enough for all coefficient rows and the
entire radix block. The acted grid and the grid for the adjoint
satisfy the finite kernel criterion, including in degree zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianMultinomialWeights (fock subst_fock)
open GaussianRationalRightMapRank (rightMap)
open GaussianReproducingKernel (rowGram subst_rowGram)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same flip)
open TerminalDiagramRadix (diagramDegree diagramRadix subst_diagramDegree subst_diagramRadix)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d E M y H : PTm n} {g : PTm 2}

def weightTable (L d N H : PTm n) :=
  let t := diagramDegree L d
  fock (succ t) N t (succ H)

def fockOperator (L d N r H : PTm n) :=
  rowGram (flagBuffer L d H) (weightTable L d N H) r (succ H)

def fockHorizon (L d N : PTm n) :=
  flagDegree L d + pw (diagramRadix L d) N

ipra_subst [weightTable,fockOperator,fockHorizon]

theorem fock_action (A : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (size : Γ ⊢[PRAAx] le (flagDegree (labelled g D E d M y) d) H)
    (width : Γ ⊢[PRAAx] le (pw (diagramRadix (labelled g D E d M y) d) (coordinateCount E M))
      (succ H)) :
    let r := retainedFillingCount D d
    let U := operator D (byGroup g A d y) d
    let B := fockOperator (labelled g D E d M y) d (coordinateCount E M) r H
    Γ ⊢[PRAAx] same (rightMap B U r r r) (rightMap U B r r r) r r := by
  intro r U B
  let L := labelled g D E d M y
  let b := diagramRadix L d
  exact flip (flag_buffer_commute H hd c h (A := U) (Z := grid E A M b (succ H))
    (Z' := grid E (adjoints E A M) M b (succ H))
    (grid_pairing A (le_succ_self (diagramDegree L d)) width)
    (grid_action A hd c h size) (adjoint_grid_action A hd c h size))

theorem fock_commutes (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    let N := coordinateCount E M
    let B := fockOperator L d N (retainedFillingCount D d) (fockHorizon L d N)
    Γ ⊢[PRAAx] commutesGrouped g B D d y := by
  refine .allI ?_
  have hd' := hd.shift
  have c' := c.shift
  have h' := h.shift
  simp only [Fm.shift,Syn.shift,subst_covers,subst_fillingValid,subst_assignedDimensions,
    subst_fockOperator,subst_labelled,subst_coordinateCount,subst_retainedFillingCount,
    subst_fockHorizon] at hd' c' h' ⊢
  exact fock_action (var 0) hd' c' h' (le_add_right _ _) (le_trans (le_add_left _ _) (le_succ_self _))

#print axioms subst_weightTable
#print axioms subst_fockOperator
#print axioms subst_fockHorizon
#print axioms fock_action
#print axioms fock_commutes

end LeanProofs.IPRA.Analysis.GaussianFillingAction
