import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixDistributivity
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalMinorReader
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedFrameProducts
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockProducts

/-! # The two product maps on the signed isotropic lists

Each coordinate system kills the isotropic columns of its own frame.
Reading in the opposite order leaves the first columns of the two
frame products on the diagonal. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (hcatMat vcatMat subMat)
open RationalBlockTriangular (zeroMat matNeg matMul_vcat_left matEq_vcatMat matNeg_congr_matEq
  matMul_zero_right)
open RationalBorderedColumns (initial first_columns unborderedColumns)
open RationalBorderPairing (vcat_zero)
open RationalBorderScale (border)
open RationalImageIntersection (directSum)
open RationalKernelProduct (scalar_rows)
open RationalMatrixDistributivity (matMul_neg_left matMul_neg_right matNeg_neg)
open RationalBlockPartitions (matMul_vcat_hcat_blocks matEq_blocks)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B p h r d : PTm n}

def signedColumns (F d r : PTm n) := matNeg (subMat F zero zero d r) d r

def signedLists (F B d r : PTm n) :=
  hcatMat (signedColumns F d r) (signedColumns B d r) d r r

def productRows (x : Coordinates n) (N h r d : PTm n) :=
  let G := matMul (border N h) x.negPart h h d
  matNeg (vcatMat x.constraint (matNeg G h d) r h d) (r+h) d

def oppositeRows (x y : Coordinates n) (N h r d : PTm n) :=
  vcatMat (y.productRows N h r d) (x.productRows N h r d) (r+h) (r+h) d

theorem read_signed (x : Coordinates n) (F N h r d : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (x.productRows N h r d) (signedColumns F d r) (r+h) d r)
      (unborderedColumns (x.products F N h r d) r h) (r+h) r := by
  let G := matMul (border N h) x.negPart h h d
  let T := vcatMat x.constraint (matNeg G h d) r h d
  let J := subMat F zero zero d r
  have sign := matEq_trans (matMul_neg_left (Γ := Γ) T (matNeg J d r) (r+h) d r)
    (matEq_trans (matNeg_congr_matEq (matMul_neg_right T J (r+h) d r)) (matNeg_neg _ _ _))
  have scale := matEq_trans (matMul_assoc (Γ := Γ) (border N h) x.negPart F h h d (r+h))
    (scalar_rows N _ (r+h) h)
  have prod := matEq_trans (matMul_vcat_left (Γ := Γ) x.constraint (matNeg G h d) F r h d (r+h))
    (matEq_vcatMat (matEq_refl _ _ _) (matEq_trans (matMul_neg_left G F h d (r+h))
      (matNeg_congr_matEq scale)))
  refine matEq_trans sign (matEq_trans (matMul_congr_right T _ _ _
    (matEq_symm (first_columns F d r h))) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc T F (initial r h) (r+h) d (r+h) r))
    (matMul_congr_left _ _ _ _ prod)

theorem kill_signed (x : Coordinates n) (N : PTm n) (frame : Γ ⊢[PRAAx] x.frame F p h r d) :
    Γ ⊢[PRAAx] matEq (matMul (x.productRows N h r d) (signedColumns F d r) (r+h) d r)
      (zeroMat (r+h) r) (r+h) r := by
  have eq := x.shared_product N frame (matEq_refl (matMul F
    (vcatMat (identityMat r) (zeroMat h r) r h r) d (r+h) r) d r)
  exact matEq_trans (x.read_signed F N h r d) (matEq_trans eq
    (matEq_trans (matEq_vcatMat (matEq_refl _ _ _) (matMul_zero_right _ _ _ _)) (vcat_zero _ _ _)))

theorem read_lists (x y : Coordinates n) (N : PTm n)
    (front : Γ ⊢[PRAAx] x.frame F p h r d) (back : Γ ⊢[PRAAx] y.frame B p h r d) :
    let A := unborderedColumns (y.products F N h r d) r h
    let C := unborderedColumns (x.products B N h r d) r h
    Γ ⊢[PRAAx] matEq (matMul (x.oppositeRows y N h r d) (signedLists F B d r) (r+h+(r+h)) d (r+r))
      (directSum A C (r+h) (r+h) r r) (r+h+(r+h)) (r+r) :=
  matEq_trans (matMul_vcat_hcat_blocks _ _ _ _ (r+h) (r+h) d r r)
    (matEq_blocks (y.read_signed F N h r d) (y.kill_signed N back) (x.kill_signed N front)
      (x.read_signed B N h r d))

#print axioms read_signed
#print axioms kill_signed
#print axioms read_lists

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
