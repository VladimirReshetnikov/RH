import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphBalance
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphPullback
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphRelation
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphModel

/-! # The two graph identities in one ambient chart

Pull the coordinates through the two ambient isometries.
For the mixed pairing only the first isometry and the
transition equation between the two frames are needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open GaussianRationalRowIndependence (transpose)
open PairedDiscriminants (differenceIdentity)
open RationalBlockMatrices (blockDiagMat)
open RationalBlockTriangular (matAdd)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram matSub)
open RationalSelectedTests (forms)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J C G F F' K p h d r U V D E : PTm n}

theorem frame_balance (x : Coordinates n)
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d) :
    let H := blockDiagMat J C p h
    let z := x.compose F p h d r
    Γ ⊢[PRAAx] balance H H (x.exchangeWith z p h d) (z.exchangeWith x p h d)
      (x.system z r r d) (x.multiplier z r r d) (p+h) d (r+r) := by
  have base := x.of_model gram
  exact x.balanced _ base (x.split_isometry _ base (x.change_compose F p h d r) iso)

theorem frame_difference (x : Coordinates n)
    (gram : Γ ⊢[PRAAx] matEq (metricGram (model J C p h r) (x.chart p h d r) (p+h+(r+r)) d) G d d)
    (iso : Γ ⊢[PRAAx] matEq (metricGram G F d d) G d d)
    (transition : Γ ⊢[PRAAx] matEq (matMul F K d d d) F' d d) :
    let H := blockDiagMat J C p h
    let z := x.compose F p h d r
    let w := x.compose F' p h d r
    let b := p+h
    let a := r+r
    let A := x.exchangeWith z p h d
    let B := z.exchangeWith x p h d
    let P := x.exchangeWith w p h d
    let Q := w.exchangeWith x p h d
    let R := x.system z r r d
    let S := x.system w r r d
    let L := x.multiplier w r r d
    let T := transpose (x.multiplier z r r d) a d
    (Γ ⊢[PRAAx] matEq (matMul U A b b d) (matAdd B (matMul D R b a d) b d) b d) →
    (Γ ⊢[PRAAx] matEq (matMul V P b b d) (matAdd Q (matMul E S b a d) b d) b d) →
    (Γ ⊢[PRAAx] differenceIdentity H H U V A P G K R S
      (matSub L (matMul (forms H D b a) (matMul V P b b d) a b d) a d)
      (matSub T (matMul (forms H B b d) E d b a) d a) d b a a) := by
  intro H z w b a A B P Q R S L T left right
  have base := x.of_model gram
  have frame := x.split_isometry z base (x.change_compose F p h d r) iso
  exact x.difference x z w base (z.change_right z w frame (x.compose_change p h r transition))
    left right

#print axioms frame_balance
#print axioms frame_difference

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
