import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeExtend

/-! Tensor the frame and its signed inverse. Both enlarged matrices have
literal integer cells. Their product is the exact identity, including at
primes other than the one used to choose the frame. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalNaturalScale (subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadNeighborSplitWeak (subst_liftTable)
open SpreadNeighborTraceForm (subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open GaussianRationalHorner (subst_qmul)
open SpreadCodedKroneckerDeterminant
open SpreadOrthogonalProjector (subst_adjoint)
open SpreadMatrixTrace (same flip subst_same)
variable {A B C D X Y m u : PTm n}


private theorem agree {X Y : PTm n} (h : Γ ⊢[PRAAx] isKron X A B m m u u)
    (g : Γ ⊢[PRAAx] isKron Y A B m m u u) :
    Γ ⊢[PRAAx] same X Y (m*u) (m*u) := by
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [h,g] using [subst_isKron]
  exact (isKron_at h hi hj).eqTrans (isKron_at g hi hj).eqSymm

theorem expand_exact (u : PTm n)
    (inv : Γ ⊢[PRAAx] same (rightMap A B m m m) (matId m) m m) :
    let N := m*u
    Γ ⊢[PRAAx] same (rightMap (expand A m u) (expand B m u) N N N) (matId N) N N := by
  have h := tensor_product (expand_spec A m u (Γ := Γ)) (expand_spec B m u)
  exact agree (tensor_congr h (same_refl _ _ _) (flip inv)
    (flip (rightMap_id_left _ _ _ (matId_canonical u)))) (tensor_id _ _)

theorem four_integer (a b c d : PTm n) : Γ ⊢[PRAAx] integerCells (four a b c d) two := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] using [subst_four,subst_isIntCell,subst_cell]
  exact isIntCell_congr (four_at _ _ _ _ hi hj).eqSymm (isIntCell_natural _)

theorem id_integer (u : PTm n) : Γ ⊢[PRAAx] integerCells (matId u) u :=
  GaussianIntegerCells.integerCells_matId u

theorem back_integer (x w : PTm n) : Γ ⊢[PRAAx] integerCells (back x w) two := by
  unfold back integerCells integerRow
  ipra_enter [hi,hj] using [subst_four,subst_matSub,subst_isIntCell,subst_cell]
  exact isIntCell_congr (matSub_at _ _ _ _ _ _ hi hj).eqSymm
    (isIntCell_qadd (integerCells_at (four_integer _ _ _ _) hi hj)
      (isIntCell_qnegative (integerCells_at (four_integer _ _ _ _) hi hj)))

theorem expanded_frame (x w u : PTm n) :
    let U := expand (frame x w) two u
    let F := expand (back x w) two u
    let N := two*u
    Γ ⊢[PRAAx] integerCells U N ⋏ integerCells F N ⋏
      same (rightMap U F N N N) (matId N) N N :=
  .andI (integerCells_of_isKron (expand_spec _ _ _) (four_integer _ _ _ _) (id_integer _))
    (.andI (integerCells_of_isKron (expand_spec _ _ _) (back_integer _ _) (id_integer _))
      (expand_exact u (frame_inverse x w)))

#print axioms expanded_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
