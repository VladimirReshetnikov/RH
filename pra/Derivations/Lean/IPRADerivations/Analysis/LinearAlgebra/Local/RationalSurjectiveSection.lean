import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageReader
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSplitWidth
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingRetraction

/-! # A section of the integral image of a surjective matrix

A right inverse of P makes the reader D a two-sided inverse of P H.
In particular P H is square with nonzero determinant. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralProjection

open_ipra
open RationalMatrixAlgebra
open RationalMetricPairing (nonzero_det_of_left_inverse)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P X D B H b m q : PTm n}

theorem reader_left (proj : Γ ⊢[PRAAx] projection P B H b m q)
    (eq : Γ ⊢[PRAAx] matEq (matMul D P q b m) B q m) :
    Γ ⊢[PRAAx] matEq (matMul D (matMul P H b m q) q b q) (identityMat q) q q :=
  matEq_trans (matEq_symm (matMul_assoc D P H q b m q))
    (matEq_trans (matMul_congr_left H q m q eq) proj.andE₂.andE₂.andE₁)

theorem reader_inverse (right : Γ ⊢[PRAAx] matEq (matMul P X b m b) (identityMat b) b b)
    (proj : Γ ⊢[PRAAx] projection P B H b m q)
    (eq : Γ ⊢[PRAAx] matEq (matMul D P q b m) B q m) :
    let T := matMul P H b m q
    Γ ⊢[PRAAx] matEq (matMul D T q b q) (identityMat q) q q ⋏
      matEq (matMul T D b q b) (identityMat b) b b := by
  let T := matMul P H b m q
  have left := reader_left proj eq
  have fix := matEq_trans (matMul_assoc T D P b q b m)
    (matEq_trans (matMul_congr_right T b q m eq) proj.andE₂.andE₂.andE₂)
  let V := matMul T D b q b
  refine .andI left (matEq_trans (matEq_symm (matMul_id_right V b b)) ?_)
  exact matEq_trans (matMul_congr_right V b b b (matEq_symm right))
    (matEq_trans (matEq_symm (matMul_assoc V P X b b m b))
      (matEq_trans (matMul_congr_left X b m b fix) right))

theorem surjective (right : Γ ⊢[PRAAx] matEq (matMul P X b m b) (identityMat b) b b) :
    Γ ⊢[PRAAx] rank P b m ≐ b ⋏ nonzero (determinant (matMul P (sectionOf P b m) b m b) b) := by
  have inv := reader_inverse right (selected P b m) (read P b m)
  have left := inv.andE₁
  have width := RationalSplitWidth.width left inv.andE₂
  ipra_rw [width] at left using [subst_matEq,subst_matMul,subst_identityMat]
  exact .andI width (nonzero_det_of_left_inverse _ _ _ left)

#print axioms surjective

end LeanProofs.IPRA.Analysis.RationalIntegralProjection
