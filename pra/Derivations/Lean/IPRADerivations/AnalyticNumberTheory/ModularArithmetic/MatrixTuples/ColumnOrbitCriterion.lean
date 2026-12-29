import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnOrbitTrace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalJointSolution

/-! # An orbit criterion with no free reverse matrix

The left and right products in the orbit construction share one
reverse matrix. The simultaneous solution test computes such a
matrix whenever the three conditions pass. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
set_option maxRecDepth 25800

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSingular (field)
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded
open PackedRectangle (signatureDepth multiplicativeAction commutingTest)
open GaussianRationalRowIndependence (transpose subst_transpose)
open RationalInnerInverse
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {A : PTm 2}
  {q p d f j r t a h c U m y l X Z D : PTm n}

def orbitCriterion (A : PTm 2) (q p d f j r t a h c U m y l X Z : PTm n) :=
  let k := l*Simultaneous.total q p d f
  let H := orbitMatrix A q p d f j a h c U m y l Z
  let B := fixedAction q p d f j r t l zero
  twoSidedTest H (matMul H B m k k) (testedIdentity A q d a h c U m y) (transpose X k k) m k m k

ipra_subst orbitCriterion [subst_twoSidedTest,subst_orbitMatrix,subst_matMul,subst_fixedAction,
  subst_testedIdentity,subst_transpose,Simultaneous.subst_total]

theorem orbitCriterion.of_products
    (src : let k := l*Simultaneous.total q p d f
      let H := orbitMatrix A q p d f j a h c U m y l Z
      Γ ⊢[PRAAx] matEq (testedIdentity A q d a h c U m y) (matMul H D m k m) m m)
    (tgt : let k := l*Simultaneous.total q p d f
      let H := orbitMatrix A q p d f j a h c U m y l Z
      Γ ⊢[PRAAx] matEq (matMul (matMul D H k m k) (fixedAction q p d f j r t l zero) k k k)
        (transpose X k k) k k) :
    Γ ⊢[PRAAx] orbitCriterion A q p d f j r t a h c U m y l X Z :=
  twoSidedTest.of_solution src (matEq_trans (matEq_symm tgt) (matMul_assoc _ _ _ _ _ _ _))

theorem orbitCriterion.exactTrace (hf : Γ ⊢[PRAAx] field q d) (hp : Γ ⊢[PRAAx] le two p)
    (hj : Γ ⊢[PRAAx] lt j f)
    (act : Γ ⊢[PRAAx] multiplicativeAction A (pw q (signatureDepth a d h)) d m y)
    (comm : Γ ⊢[PRAAx] commutingTest A (pw q (signatureDepth a d h)) d m y U)
    (hr : Γ ⊢[PRAAx] lt r (pw (Tuple.total q d one) j))
    (ht : Γ ⊢[PRAAx] lt t (pw (Tuple.total q d one) (monus f (succ j))*Tuple.total p d f))
    (ok : Γ ⊢[PRAAx] orbitCriterion A q p d f j r t a h c U m y l X Z) :
    Γ ⊢[PRAAx] exactSlotTrace A q p d f j r t a h c U m y l X := by
  dsimp only [orbitCriterion] at ok
  have sol := twoSidedTest.solve ok
  exact orbitMatrix.exactTrace hf hp hj act comm hr ht sol.andE₁
    (matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_symm sol.andE₂))

#print axioms orbitCriterion.of_products
#print axioms orbitCriterion.exactTrace

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames.PrimaryFamily
