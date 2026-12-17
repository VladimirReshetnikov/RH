import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSaturationProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailSelection

/-! # Shared isotropic tails are invisible to both product maps

Use the same common column equations as the retained determinant.
Both lists are projected together, without assuming a basis of their
intersection in advance. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat matEq_vcatMat matMul_zero_right matMul_vcat_left matMul_zero_left)
open RationalBorderedColumns (initial unborderedColumns tailBlock)
open RationalBorderPairing (vcat_zero hcat_zero)
open RationalImageIntersection (directSum directSum_product)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B A C A' C' p h d j k : PTm n}

def sharedTails (F B A A' d j k : PTm n) :=
  let r := j+k
  matMul (signedLists F B d r) (directSum (tailBlock A' j k) (tailBlock A j k) r r k k)
    d (r+r) (k+k)

theorem tail_zero (x : Coordinates n) (N : PTm n)
    (front : Γ ⊢[PRAAx] x.frame F p h (j+k) d)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (tailBlock A j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (j+k) h k) d (j+k+h) k) d k) :
    let r := j+k
    let M := x.products B N h r d
    Γ ⊢[PRAAx] matEq (matMul (unborderedColumns M r h) (tailBlock A j k) (r+h) r k)
      (zeroMat (r+h) k) (r+h) k := by
  intro r M
  have cols := matEq_trans (matMul_vcat_left (Γ := Γ) (identityMat r) (zeroMat h r)
      (tailBlock A j k) r h r k)
    (matEq_vcatMat (matMul_id_left _ _ _) (matMul_zero_left _ _ _ _))
  refine matEq_trans (matMul_assoc M (initial r h) _ (r+h) (r+h) r k)
    (matEq_trans (matMul_congr_right M _ _ _ cols) ?_)
  exact matEq_trans (x.shared_product N front tail) (matEq_trans
    (matEq_vcatMat (matEq_refl _ _ _) (matMul_zero_right _ _ _ _)) (vcat_zero r h k))

theorem shared_zero (x y : Coordinates n) (N : PTm n)
    (front : Γ ⊢[PRAAx] x.frame F p h (j+k) d) (back : Γ ⊢[PRAAx] y.frame B p h (j+k) d)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (tailBlock A j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (rev : Γ ⊢[PRAAx] matEq (matMul F
      (vcatMat (tailBlock A' j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul B (vcatMat C' (zeroMat h k) (j+k) h k) d (j+k+h) k) d k) :
    let r := j+k
    let b := r+h
    Γ ⊢[PRAAx] matEq (matMul (x.oppositeRows y N h r d) (sharedTails F B A A' d j k)
      (b+b) d (k+k)) (zeroMat (b+b) (k+k)) (b+b) (k+k) := by
  intro r b
  have rows := x.read_lists y N front back
  have both := directSum_product (y.tail_zero N back rev) (x.tail_zero N front tail)
  refine matEq_trans (matEq_symm (matMul_assoc _ _ _ (b+b) d (r+r) (k+k)))
    (matEq_trans (matMul_congr_left _ _ _ _ rows) (matEq_trans both ?_))
  exact matEq_trans (matEq_vcatMat (hcat_zero b k k) (hcat_zero b k k)) (vcat_zero b b (k+k))

#print axioms tail_zero
#print axioms shared_zero

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
