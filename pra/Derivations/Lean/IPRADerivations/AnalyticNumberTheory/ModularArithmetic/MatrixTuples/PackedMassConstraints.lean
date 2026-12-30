import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMassMaskProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors

/-! # A homogeneous system for the selected cell identities

Subtract the two mask matrices before applying the shared column.
A zero product forces equality of the masses at each chart hit. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
set_option maxRecDepth 28700

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalBlockTriangular (zeroMat)
open RationalFiberSum (columnWeight)
open RationalMatrixAlgebra (matEq matEq_at matEq_trans matEq_symm matMul)
open RationalMatrixTraceAndProjectors (matSub subst_matSub matMul_sub_left matEq_of_matSub_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B H : PTm 2} {p a m L v j h u R x N W : PTm n}

def massConstraints (F G B H : PTm 2) (p a m h L y N : PTm n) :=
  matSub (massMatrix F G B H false p a m h L y N)
    (massMatrix F G B H true p a m h L y N) (massHeight p a m L) N

ipra_subst massConstraints [subst_matSub,subst_massMatrix,subst_massHeight]

theorem massConstraints.balance
    (hv : Γ ⊢[PRAAx] lt v (L * pieceLimit p a m))
    (hj : Γ ⊢[PRAAx] lt j (massWidth p a m))
    (on : Γ ⊢[PRAAx] massGate F G B p a m L (readingContext p a m h u R x) (quo v (pieceLimit p a m))
      (rem v (pieceLimit p a m)) j ≐ one)
    (z : let M := massHeight p a m L
      Γ ⊢[PRAAx] matEq (matMul (massConstraints F G B H p a m h L
        (readingContext p a m h u R x) N) W M N one) (zeroMat M one) M one) :
    let y := readingContext p a m h u R x
    let b := fstT (rem v (pieceLimit p a m))
    let w := listedArgs L y W
    let K := listedWeights H columnWeight
    Γ ⊢[PRAAx] rationalEq
      (cellMass deepLifts K p a m b N (listedLiftArgs p a m h) w j)
      (standardMass deepLifts K p a m N (listedLiftArgs p a m h) w (orbitMinimum (pieceModulus p a) m j)) := by
  intro y b w K
  let M := massHeight p a m L
  let A := massMatrix F G B H false p a m h L y N
  let C := massMatrix F G B H true p a m h L y N
  have eq := matEq_of_matSub_zero (matEq_trans (matEq_symm (matMul_sub_left A C W M N one)) z)
  have e := matEq_at eq (Order.mul_add_lt_mul hv hj) (le_refl one)
  have fst := massMatrix_target H h u R x N W hv hj on
  have snd := massMatrix_source H h u R x N W hv hj on
  exact rationalEq_trans (rationalEq_of_eq fst.eqSymm) (rationalEq_trans e (rationalEq_of_eq snd))

#print axioms massConstraints.balance

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
