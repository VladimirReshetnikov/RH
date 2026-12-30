import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalComplexSimilarity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicInverse

/-! # Moving a complex scalar through a realified map

The real and imaginary blocks separately intertwine scalar multiplication.
For a nonsingular square map the inverse commutes with the same scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRealification

open_ipra

open RationalBlockTriangular (matAdd_congr_matEq)
open RationalCyclicAction (commute_inverse)
open RationalKroneckerProduct (matKron matMul_matKron matKron_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixDistributivity (matMul_add_left matMul_add_right)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem tensor_intertwine (a b X m s : PTm n) {K : PTm n}
    (comm : Γ ⊢[PRAAx] matEq (matMul (scalarPlane a b) K two two two)
      (matMul K (scalarPlane a b) two two two) two two) :
    let T := matKron X K m s two two
    Γ ⊢[PRAAx] matEq (matMul (scalarAction a b m) T (m*two) (m*two) (s*two))
      (matMul T (scalarAction a b s) (m*two) (s*two) (s*two)) (m*two) (s*two) :=
  ipra_chain matEq_trans with matEq_symm [
    matMul_matKron (identityMat m) (scalarPlane a b) X K m m s two two two,
    matKron_congr_matEq (matEq_trans (matMul_id_left X m s) (matEq_symm (matMul_id_right X m s))) comm,
    ← matMul_matKron X K (identityMat s) (scalarPlane a b) m s s two two two]

theorem scalarAction_realify (a b X Y m s : PTm n) :
    let T := realify X Y m s
    Γ ⊢[PRAAx] matEq (matMul (scalarAction a b m) T (m*two) (m*two) (s*two))
      (matMul T (scalarAction a b s) (m*two) (s*two) (s*two)) (m*two) (s*two) := by
  intro T
  have turn : Γ ⊢[PRAAx] matEq (matMul (scalarPlane a b) J two two two)
      (matMul J (scalarPlane a b) two two two) two two := by
    unfold scalarPlane
    ipra_mat_expr
  have unit := matEq_trans (matMul_id_right (Γ := Γ) (scalarPlane a b) two two)
    (matEq_symm (matMul_id_left (scalarPlane a b) two two))
  exact ipra_chain matEq_trans with matEq_symm [matMul_add_right _ _ _ _ _ _,
    matAdd_congr_matEq (tensor_intertwine a b X m s unit) (tensor_intertwine a b Y m s turn),
    ← matMul_add_left _ _ _ _ _ _]

theorem scalarAction_ratInv_realify (a b : PTm n) {X Y s : PTm n}
    (hn : Γ ⊢[PRAAx] nonzero (determinant (realify X Y s s) (s*two))) :
    let r := s*two
    let H := ratInv (realify X Y s s) r
    Γ ⊢[PRAAx] matEq (matMul (scalarAction a b s) H r r r)
      (matMul H (scalarAction a b s) r r r) r r :=
  commute_inverse (W := scalarAction a b s) (X := realify X Y s s)
    (Y := ratInv (realify X Y s s) (s*two)) (m := s*two)
    (scalarAction_realify a b X Y s s) (ratInv_mul_right _ _ hn) (ratInv_mul_left _ _ hn)

#print axioms scalarAction_realify
#print axioms scalarAction_ratInv_realify

end LeanProofs.IPRA.Analysis.RationalRealification
