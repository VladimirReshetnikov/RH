import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwoByTwoGram
import IPRADerivations.Analysis.RationalArithmetic.Representations.NaturalCodeTactic
import IPRADerivations.DiophantineNumberTheory.FourSquares

/-! # Quaternion multiplication as a rational Gram factor

Group four coordinates into two pairs. Multiplication has block form
[X Y; −Y X], where X is a complex scalar and Y is a reflection
times a complex scalar. Its Gram matrix is the sum of four squares
times the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.RationalQuaternion

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.FourSquaresAlgebra (N4)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (add negative subst_negative)
open RationalBlockPartitions (blocks subst_blocks)
open RationalBlockTriangular (matAdd_congr_matEq)
open RationalLocalJacobi (matEq_blocks blocks_mul_blocks transpose_blocks)
open RationalMatrixAlgebra
open RationalTwoByTwo (square subst_square dot product transpose_square sum_square gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rotation (a b : PTm n) := square (natCode a) (natCode b) (negative (natCode b)) (natCode a)

def reflection (c d : PTm n) := square (natCode c) (natCode d) (natCode d) (negative (natCode c))

def opposite (c d : PTm n) :=
  square (negative (natCode c)) (negative (natCode d)) (negative (natCode d)) (natCode c)

def scalarPair (t : PTm n) := square (natCode t) (natCode zero) (natCode zero) (natCode t)

def quaternion (a b c d : PTm n) :=
  blocks (rotation a b) (reflection c d) (opposite c d) (rotation a b) two two two two

ipra_subst rotation [subst_square,subst_natCode,subst_negative]
ipra_subst reflection [subst_square,subst_natCode,subst_negative]
ipra_subst opposite [subst_square,subst_natCode,subst_negative]
ipra_subst scalarPair [subst_square,subst_natCode]
ipra_subst quaternion [subst_blocks,subst_rotation,subst_reflection,subst_opposite]

private theorem pairing {a b c d e f g h i j k l m o p q u v w x : PTm n}
    (hu : Γ ⊢[PRAAx] add (dot a c i k) (dot e g m p) ≐ u)
    (hv : Γ ⊢[PRAAx] add (dot a c j l) (dot e g o q) ≐ v)
    (hw : Γ ⊢[PRAAx] add (dot b d i k) (dot f h m p) ≐ w)
    (hx : Γ ⊢[PRAAx] add (dot b d j l) (dot f h o q) ≐ x) :
    Γ ⊢[PRAAx] matEq (RationalBlockPartitions.dot
      (transpose (square a b c d) two two) (transpose (square e f g h) two two)
      (square i j k l) (square m o p q) two two two two) (square u v w x) two two := by
  refine matEq_trans (matAdd_congr_matEq ?_ ?_) (sum_square hu hv hw hx)
  · exact matEq_trans (matMul_congr_left _ _ _ _ (transpose_square _ _ _ _))
      (product (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _))
  exact matEq_trans (matMul_congr_left _ _ _ _ (transpose_square _ _ _ _))
    (product (.eqRefl _) (.eqRefl _) (.eqRefl _) (.eqRefl _))

private theorem tl (a b c d : PTm n) :
    Γ ⊢[PRAAx] matEq (RationalBlockPartitions.dot
      (transpose (rotation a b) two two) (transpose (opposite c d) two two)
      (rotation a b) (opposite c d) two two two two) (scalarPair (N4 a b c d)) two two := by
  unfold rotation opposite scalarPair N4
  apply pairing <;> unfold dot <;> ipra_natcode

private theorem tr (a b c d : PTm n) :
    Γ ⊢[PRAAx] matEq (RationalBlockPartitions.dot
      (transpose (rotation a b) two two) (transpose (opposite c d) two two)
      (reflection c d) (rotation a b) two two two two) (scalarPair zero) two two := by
  unfold rotation opposite reflection scalarPair
  apply pairing <;> unfold dot <;> ipra_natcode

private theorem bl (a b c d : PTm n) :
    Γ ⊢[PRAAx] matEq (RationalBlockPartitions.dot
      (transpose (reflection c d) two two) (transpose (rotation a b) two two)
      (rotation a b) (opposite c d) two two two two) (scalarPair zero) two two := by
  unfold rotation opposite reflection scalarPair
  apply pairing <;> unfold dot <;> ipra_natcode

private theorem br (a b c d : PTm n) :
    Γ ⊢[PRAAx] matEq (RationalBlockPartitions.dot
      (transpose (reflection c d) two two) (transpose (rotation a b) two two)
      (reflection c d) (rotation a b) two two two two) (scalarPair (N4 a b c d)) two two := by
  unfold rotation reflection scalarPair N4
  apply pairing <;> unfold dot <;> ipra_natcode

theorem quaternion_blocks (a b c d : PTm n) :
    let t := scalarPair (N4 a b c d)
    Γ ⊢[PRAAx] matEq (gram (quaternion a b c d) (two+two) (two+two))
      (blocks t (scalarPair zero) (scalarPair zero) t two two two two) (two+two) (two+two) :=
  matEq_trans (matMul_congr_left _ _ _ _ (transpose_blocks _ _ _ _ _ _ _ _))
    (matEq_trans (blocks_mul_blocks _ _ _ _ _ _ _ _ _ _ _ _ _ _)
      (matEq_blocks (tl a b c d) (tr a b c d) (bl a b c d) (br a b c d)))

#print axioms quaternion_blocks

end LeanProofs.IPRA.Analysis.RationalQuaternion
