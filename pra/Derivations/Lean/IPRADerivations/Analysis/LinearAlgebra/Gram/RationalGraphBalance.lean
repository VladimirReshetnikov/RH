import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphDefect
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelDifference

/-! # Metric balance and the pairing difference from the same splitting

With one frame the ambient pairings cancel. For two frames,
the residual ambient pairing is exactly the difference used
by the congruence argument on the lifted columns. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 10300

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open PairedDiscriminants (differenceIdentity)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (matAdd matAdd_comm matAdd_zero_left matAdd_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_self matAdd_sub_cancel)
open RationalSelectedTests (forms)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J C G K p h d r s U V D E : PTm n}

private theorem restore {A B L : PTm n}
    (eq : Γ ⊢[PRAAx] matEq (matSub A B d d) (matAdd (matSub G G d d) L d d) d d) :
    Γ ⊢[PRAAx] matEq A (matAdd B L d d) d d := by
  have sub := matEq_trans eq (matEq_trans (matAdd_congr_matEq (matSub_self G d d)
    (matEq_refl L d d)) (matAdd_zero_left L d d))
  exact matEq_trans (matEq_symm (matAdd_sub_cancel A B d d))
    (matEq_trans (matAdd_congr_matEq sub (matEq_refl _ d d)) (matAdd_comm L B d d))

theorem balanced (x z : Coordinates n)
    (first : Γ ⊢[PRAAx] x.split x J C G p h d r)
    (second : Γ ⊢[PRAAx] z.split z J C G p h d s) :
    let H := blockDiagMat J C p h
    Γ ⊢[PRAAx] balance H H (x.exchangeWith z p h d) (z.exchangeWith x p h d)
      (x.system z r s d) (x.multiplier z r s d) (p+h) d (r+s) :=
  restore (x.mixed x z z first second)

theorem difference (x y z w : Coordinates n)
    (first : Γ ⊢[PRAAx] x.split y J C G p h d r)
    (second : Γ ⊢[PRAAx] z.split w J C (matMul G K d d d) p h d s) :
    let H := blockDiagMat J C p h
    let b := p+h
    let a := r+s
    let A := x.exchangeWith z p h d
    let B := z.exchangeWith x p h d
    let P := y.exchangeWith w p h d
    let Q := w.exchangeWith y p h d
    let R := x.system z r s d
    let S := y.system w r s d
    let L := y.multiplier w r s d
    let T := transpose (x.multiplier z r s d) a d
    (Γ ⊢[PRAAx] matEq (matMul U A b b d) (matAdd B (matMul D R b a d) b d) b d) →
    (Γ ⊢[PRAAx] matEq (matMul V P b b d) (matAdd Q (matMul E S b a d) b d) b d) →
    (Γ ⊢[PRAAx] differenceIdentity H H U V A P G K R S
      (matSub L (matMul (forms H D b a) (matMul V P b b d) a b d) a d)
      (matSub T (matMul (forms H B b d) E d b a) d a) d b a a) := by
  intro H b a A B P Q R S L T left right
  exact graph_subtract (x.mixed y z w first second) (graph_pairing H left right)

#print axioms balanced
#print axioms difference

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
