import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMassMaskRead
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedMaskedMass

/-! # Reading the two cell masses by ordinary matrix products

Each active row selects the original weights on one lattice
and the weights on its comparison lattice. Both products use
the same column, including its signs. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 24300

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open RationalFiberSum (columnWeight maskMatrix subst_maskMatrix readsMask)
open RationalMatrixAlgebra (matMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G B : PTm 2} {p a m L v j : PTm n}

def massMatrix (F G B H : PTm 2) (source : Bool) (p a m h L y N : PTm n) :=
  maskMatrix (massRow F G B H source) (massHeight p a m L) N (massData p a m h L y)

ipra_subst massMatrix [subst_maskMatrix,subst_massHeight,subst_massData]

theorem massMatrix_target (H : PTm 2) (h u R x N W : PTm n)
    (hv : Γ ⊢[PRAAx] lt v (L * pieceLimit p a m))
    (hj : Γ ⊢[PRAAx] lt j (massWidth p a m))
    (on : Γ ⊢[PRAAx] massGate F G B p a m L (readingContext p a m h u R x) (quo v (pieceLimit p a m))
      (rem v (pieceLimit p a m)) j ≐ one) :
    let y := readingContext p a m h u R x
    let M := massHeight p a m L
    let z := fstT (rem v (pieceLimit p a m))
    Γ ⊢[PRAAx] cell (matMul (massMatrix F G B H false p a m h L y N) W M N one)
      (v * massWidth p a m + j) zero ≐
      cellMass deepLifts (listedWeights H columnWeight) p a m z N (listedLiftArgs p a m h)
        (listedArgs L y W) j := by
  intro y M z
  have row := massRow_reads_target H h N W hj on
  exact (readsMask.product (Order.mul_add_lt_mul hv hj) row).eqTrans
    (cellMass.masked H columnWeight p a m h z j L u R x W N).eqSymm

theorem massMatrix_source (H : PTm 2) (h u R x N W : PTm n)
    (hv : Γ ⊢[PRAAx] lt v (L * pieceLimit p a m))
    (hj : Γ ⊢[PRAAx] lt j (massWidth p a m))
    (on : Γ ⊢[PRAAx] massGate F G B p a m L (readingContext p a m h u R x) (quo v (pieceLimit p a m))
      (rem v (pieceLimit p a m)) j ≐ one) :
    let y := readingContext p a m h u R x
    let M := massHeight p a m L
    Γ ⊢[PRAAx] cell (matMul (massMatrix F G B H true p a m h L y N) W M N one)
      (v * massWidth p a m + j) zero ≐
      standardMass deepLifts (listedWeights H columnWeight) p a m N (listedLiftArgs p a m h)
        (listedArgs L y W) (orbitMinimum (pieceModulus p a) m j) := by
  intro y M
  let z := fstT (rem v (pieceLimit p a m))
  have row := massRow_reads_source H h N W hj on
  exact (readsMask.product (Order.mul_add_lt_mul hv hj) row).eqTrans
    (standardMass.masked H columnWeight p a m h z (orbitMinimum (pieceModulus p a) m j) L u R x W N).eqSymm

#print axioms massMatrix_target
#print axioms massMatrix_source

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
