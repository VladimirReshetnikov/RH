import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingGroupedProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianDiagonalOrder
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.GaussianAxisProduct

/-! # Loewner bounds for the diagonal filling action

Each retained filling selects real entries from the column lists.
Bounding its product, optionally after grouping equal lists, suffices
for the full realified operator. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFillingOccupancy (assigned subst_assigned diagonal_by_group groupData subst_groupData groupBody)
open GaussianMatrixEnergy (realified subst_realified)
open GaussianRationalFiniteProduct (product_axis qprod subst_qprod)
open GaussianScalarListedDiagonal (realList subst_realList realList_at upperList realified_le)
open RationalArgmin (rationalLE rationalLE_congr subst_rationalLE)
open RationalGaussianEmbedding (axis subst_axis axis_congr)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra (identityMat)
open RationalPositiveDefiniteEquivalence (loewnerLe subst_loewnerLe)
open TerminalFillingDiagramRows (diagramRowValid subst_diagramRowValid diagram_row_at
  decodedFilling subst_decodedFilling decoded_valid)
open TerminalFillingMinorAction (selectionIn subst_selectionIn selection_in_at)
open TerminalFillingProductAction (dimension subst_dimension fillingValid subst_fillingValid
  retainedFillingCount subst_retainedFillingCount)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D L P W d m h i k M R y : PTm n} {g : PTm 2}

def realLists (D L d : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift d) ⟶
    realList (entry (Syn.shift L) (var 0)) (dimension (entry (Syn.shift D) (var 0))))

ipra_subst realLists [subst_realList,subst_dimension,subst_entry]

theorem realLists_at (a : Γ ⊢[PRAAx] realLists D L d) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] realList (entry L k) (dimension (entry D k)) := by
  ipra_elim a at k with [hk] using [realLists,subst_realList,subst_dimension,subst_entry]

theorem selected_real (a : Γ ⊢[PRAAx] realList L m) (hp : Γ ⊢[PRAAx] selectionIn P h m) :
    Γ ⊢[PRAAx] axis (selectedProduct L P h) := by
  refine product_axis _ _ _ ?_
  ipra_enter [hi] with [a,hp] using [subst_axis,subst_realList,subst_selectionIn,subst_inst2]
  exact axis_congr (selectedEntry_at _ _ _).eqSymm (realList_at a (selection_in_at hp hi))

theorem diagonalProduct_real (a : Γ ⊢[PRAAx] realLists D L d)
    (hp : Γ ⊢[PRAAx] diagramRowValid D P d) :
    Γ ⊢[PRAAx] axis (diagonalProduct D L P d) := by
  refine product_axis _ _ _ ?_
  ipra_enter [hk] with [a,hp] using [subst_axis,subst_realLists,subst_diagramRowValid,subst_inst2]
  exact axis_congr (selectedColumn_at _ _ _ _).eqSymm
    (selected_real (realLists_at a hk) (diagram_row_at _ _ _ _ hp hk))

theorem diagonalWeights_real (hd : Γ ⊢[PRAAx] fillingValid D d) (a : Γ ⊢[PRAAx] realLists D L d) :
    Γ ⊢[PRAAx] realList (diagonalWeights D L d) (retainedFillingCount D d) := by
  unfold realList
  ipra_enter [hi] with [hd,a] using [subst_fillingValid,subst_realLists,subst_axis,subst_entry,
    subst_retainedFillingCount,subst_diagonalWeights]
  exact axis_congr (diagonalWeights_at _ _ _ hi).eqSymm
    (diagonalProduct_real a (decoded_valid _ _ _ hd))

theorem operator_diagonal_le (hd : Γ ⊢[PRAAx] fillingValid D d) (a : Γ ⊢[PRAAx] realLists D L d)
    (b : Γ ⊢[PRAAx] upperList (diagonalWeights D L d) (retainedFillingCount D d) R) :
    Γ ⊢[PRAAx]
      let m := retainedFillingCount D d
      loewnerLe (realified (operator D (diagonals D L d) d) m m)
        (scaleMat R (identityMat (m*two)) (m*two) (m*two)) (m*two) := by
  dsimp only
  ipra_rw [operator_diagonal L hd] using [subst_loewnerLe,subst_realified]
  exact realified_le (diagonalWeights_real hd a) b

def groupedUpper (g : PTm 2) (D W d M y R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift (retainedFillingCount D d)) ⟶
    rationalLE (fstT (qprod (groupBody g) (Syn.shift M)
      (groupData (Syn.shift D) (Syn.shift W)
        (decodedFilling (Syn.shift D) (Syn.shift d) (var 0)) (Syn.shift d) (Syn.shift y))))
      (Syn.shift R))

ipra_subst groupedUpper [subst_retainedFillingCount,subst_rationalLE,subst_fstT,subst_qprod,
  subst_groupData,subst_decodedFilling]

theorem groupedUpper_at (b : Γ ⊢[PRAAx] groupedUpper g D W d M y R)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d)) :
    Γ ⊢[PRAAx] rationalLE (fstT (qprod (groupBody g) M
      (groupData D W (decodedFilling D d i) d y))) R := by
  ipra_elim b at i with [hi] using [groupedUpper,subst_rationalLE,subst_fstT,subst_qprod,
    subst_groupData,subst_decodedFilling]

theorem upperList_of_grouped (e : Γ ⊢[PRAAx] assigned g d M y L W)
    (b : Γ ⊢[PRAAx] groupedUpper g D W d M y R) :
    Γ ⊢[PRAAx] upperList (diagonalWeights D L d) (retainedFillingCount D d) R := by
  unfold upperList
  ipra_enter [hi] with [e,b] using [subst_assigned,subst_groupedUpper,subst_rationalLE,subst_fstT,
    subst_entry,subst_diagonalWeights,subst_retainedFillingCount]
  have p := (diagonalWeights_at _ _ _ hi).eqTrans (diagonal_by_group _ _ e)
  exact rationalLE_congr (congrFst p.eqSymm) (.eqRefl _) (groupedUpper_at b hi)

theorem operator_grouped_le (hd : Γ ⊢[PRAAx] fillingValid D d) (a : Γ ⊢[PRAAx] realLists D L d)
    (e : Γ ⊢[PRAAx] assigned g d M y L W) (b : Γ ⊢[PRAAx] groupedUpper g D W d M y R) :
    Γ ⊢[PRAAx]
      let m := retainedFillingCount D d
      loewnerLe (realified (operator D (diagonals D L d) d) m m)
        (scaleMat R (identityMat (m*two)) (m*two) (m*two)) (m*two) :=
  operator_diagonal_le hd a (upperList_of_grouped e b)

#print axioms subst_realLists
#print axioms realLists_at
#print axioms selected_real
#print axioms diagonalProduct_real
#print axioms diagonalWeights_real
#print axioms operator_diagonal_le
#print axioms subst_groupedUpper
#print axioms groupedUpper_at
#print axioms upperList_of_grouped
#print axioms operator_grouped_le

end LeanProofs.IPRA.Analysis.GaussianFillingAction
