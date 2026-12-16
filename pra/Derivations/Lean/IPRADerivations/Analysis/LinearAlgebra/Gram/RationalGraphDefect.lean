import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphExchange
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGraphSubtract
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSignedStack

/-! # A mixed pairing identity for exchanged coordinates

Each system has positive and negative coordinates, constraints
and their dual rows. Exchange the negative parts to get two
positive systems. Their pairing difference retains the change
of ambient pairing modulo the two stacked constraints. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open GaussianRationalRowIndependence (transpose)
open RationalBlockMatrices (vcatMat blockDiagMat)
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq)
open RationalMetricPairing (pairing)

structure Coordinates (n : ℕ) where
  pos : PTm n
  negPart : PTm n
  constraint : PTm n
  dual : PTm n

namespace Coordinates

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {J C p h d r s G G' : PTm n}

def exchangeWith (x y : Coordinates n) (p h d : PTm n) :=
  vcatMat x.pos y.negPart p h d

def system (x y : Coordinates n) (r s d : PTm n) :=
  vcatMat x.constraint y.constraint r s d

def multiplier (x y : Coordinates n) (r s d : PTm n) :=
  signedStack x.dual y.dual r s d

def defect (x y : Coordinates n) (d r : PTm n) :=
  matAdd (matMul (transpose x.constraint r d) y.dual d r d)
    (matMul (transpose x.dual r d) y.constraint d r d) d d

def split (x y : Coordinates n) (J C G p h d r : PTm n) :=
  matEq (matSub (pairing J x.pos y.pos p d) (pairing C x.negPart y.negPart h d) d d)
    (matAdd G (x.defect y d r) d d) d d

theorem mixed (x y z w : Coordinates n)
    (first : Γ ⊢[PRAAx] x.split y J C G p h d r)
    (second : Γ ⊢[PRAAx] z.split w J C G' p h d s) :
    let H := blockDiagMat J C p h
    let R := x.system z r s d
    let S := y.system w r s d
    let L := y.multiplier w r s d
    let T := transpose (x.multiplier z r s d) (r+s) d
    Γ ⊢[PRAAx] matEq
      (matSub (pairing H (x.exchangeWith z p h d) (y.exchangeWith w p h d) (p+h) d)
        (pairing H (z.exchangeWith x p h d) (w.exchangeWith y p h d) (p+h) d) d d)
      (matAdd (matSub G G' d d)
        (matAdd (matMul (transpose R (r+s) d) L d (r+s) d) (matMul T S d (r+s) d) d d) d d) d d := by
  intro H R S L T
  refine matEq_trans (exchange J C x.pos z.negPart y.pos w.negPart z.pos x.negPart w.pos y.negPart p h d) ?_
  refine matEq_trans (matSub_congr_matEq first second) (matEq_trans (sub_pair _ _ _ _ d d) ?_)
  refine matAdd_congr_matEq (matEq_refl _ d d) (matEq_trans (sub_pair _ _ _ _ d d) ?_)
  exact matAdd_congr_matEq (matEq_symm (signed_right _ _ _ _ r s d d))
    (matEq_symm (signed_left _ _ _ _ r s d d))

#print axioms mixed

end Coordinates
end LeanProofs.IPRA.Analysis.RationalMetricGraph
