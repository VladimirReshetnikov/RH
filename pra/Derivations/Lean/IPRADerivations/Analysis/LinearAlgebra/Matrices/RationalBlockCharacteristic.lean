import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPencil
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCharacteristicNilpotent
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTranslatedMonomial
import IPRADerivations.Analysis.RationalArithmetic.Powers.RationalDividedPowers

/-! # Nilpotence by restriction of scalars

A field of degree h acts on its regular rational representation.
At each point t the field determinant t^m acts as a scalar matrix,
so its rational determinant is t^(mh). The rational interpolation
grid and Cayley–Hamilton give a zero power with exponent mh. -/

set_option autoImplicit false
set_option maxHeartbeats 1320000
set_option maxRecDepth 25500

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra


open GaussianPolynomialLowPrefix (evaluate_congr)
open GaussianRationalCharacteristicPolynomial (polynomial subst_polynomial)
open GaussianRationalGridCoefficientEquality (gridEqual)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalPowerMinusOne (monomial subst_monomial)
open GaussianIntegralGridRemainder (monomial_evaluation)
open RationalBivariateGridCoefficients (gridPoint subst_gridPoint grid_point_embedding)
open RationalBlockAlgebraDeterminant (blockAlgDet subst_blockAlgDet determinant_eq_blockAlgDet
  isRatField subst_isRatField isRatField_comm isBlockAlgMat subst_isBlockAlgMat)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalGaussianEmbedding (embed embed_equal)
open RationalMatrixAlgebra (matEq subst_matEq determinant_congr_matEq)
open RationalMatrixScaling (scalarMat subst_scalarMat determinant_scalarMat)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalScalarPowerGaussianEmbedding (power subst_power power_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u h m A t i : PTm n}

def blockMonomialAt (A m h t : PTm n) :=
  matEq (blockAlgDet (pencilAt A (m*h) t) m h) (scalarMat (power t m) h) h h

ipra_subst blockMonomialAt [subst_matEq,subst_blockAlgDet,subst_pencilAt,subst_scalarMat,subst_power]

def blockMonomial (A m h : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m * Syn.shift h) ⟶
    blockMonomialAt (Syn.shift A) (Syn.shift m) (Syn.shift h) (gridPoint (var 0)))

ipra_subst blockMonomial [Syn.subst_shift,Syn.shift_subst,subst_blockMonomialAt,subst_gridPoint]

theorem blockMonomial_at (obs : Γ ⊢[PRAAx] blockMonomial A m h)
    (hi : Γ ⊢[PRAAx] le i (m*h)) :
    Γ ⊢[PRAAx] blockMonomialAt A m h (gridPoint i) := by
  ipra_elim obs at i with [hi] using [blockMonomial,subst_blockMonomialAt,subst_gridPoint]

theorem blockMonomial_value_of_eq {P : PTm n}
    (field : Γ ⊢[PRAAx] isRatField E u h) (hh : Γ ⊢[PRAAx] le one h)
    (hp : Γ ⊢[PRAAx] isBlockAlgMat E u m m h P)
    (eq : Γ ⊢[PRAAx] matEq P (pencilAt A (m*h) t) (m*h) (m*h))
    (obs : Γ ⊢[PRAAx] matEq (blockAlgDet P m h) (scalarMat (power t m) h) h h) :
    Γ ⊢[PRAAx] evaluate (polynomial (matrix A (m*h) (m*h)) (m*h)) (embed t) ≐
      evaluate (monomial (m*h)) (embed t) := by
  have det := ipra_chain rationalEq_trans [
    determinant_congr_matEq _ _ _ (RationalMatrixAlgebra.matEq_symm eq),
    determinant_eq_blockAlgDet _ _ _ _ _ field hh hp,determinant_congr_matEq _ _ _ obs,
    determinant_scalarMat (power t m) h,rationalEq_of_eq (RationalDividedPowers.iterated t m h)]
  exact ipra_chain [pencilAt_evaluation A (m*h) t,embed_equal _ _ det,power_embedding _ _,
    ← monomial_evaluation _ _]

theorem blockMonomial_value (field : Γ ⊢[PRAAx] isRatField E u h) (hh : Γ ⊢[PRAAx] le one h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (obs : Γ ⊢[PRAAx] blockMonomialAt A m h t) :
    Γ ⊢[PRAAx] evaluate (polynomial (matrix A (m*h) (m*h)) (m*h)) (embed t) ≐
      evaluate (monomial (m*h)) (embed t) :=
  blockMonomial_value_of_eq field hh (block_pencil t (isRatField_comm field).andE₁ ha)
    (RationalMatrixAlgebra.matEq_refl _ _ _) obs

theorem blockMonomial_grid (field : Γ ⊢[PRAAx] isRatField E u h) (hh : Γ ⊢[PRAAx] le one h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (obs : Γ ⊢[PRAAx] blockMonomial A m h) :
    Γ ⊢[PRAAx] gridEqual (polynomial (matrix A (m*h) (m*h)) (m*h)) (monomial (m*h)) (m*h) := by
  unfold gridEqual
  ipra_enter [hi] with [field,hh,ha,obs] using [subst_isRatField,subst_isBlockAlgMat,subst_blockMonomial,
    subst_evaluate,subst_polynomial,subst_matrix,subst_monomial,GaussianRationalFiniteGridIdentity.subst_gridPoint]
  ipra_scope j sh Δ
  exact ipra_chain [← evaluate_congr (grid_point_embedding j),
    blockMonomial_value field hh ha (blockMonomial_at obs hi),evaluate_congr (grid_point_embedding j)]

theorem blockMonomial_nilpotent (field : Γ ⊢[PRAAx] isRatField E u h) (hh : Γ ⊢[PRAAx] le one h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (obs : Γ ⊢[PRAAx] blockMonomial A m h) :
    Γ ⊢[PRAAx] matEq (RationalCyclicAction.power A (m*h) (m*h)) (zeroMat (m*h) (m*h)) (m*h) (m*h) :=
  nilpotent_of_monomial (blockMonomial_grid field hh ha obs)

#print axioms blockMonomial_at
#print axioms blockMonomial_value_of_eq
#print axioms blockMonomial_value
#print axioms blockMonomial_grid
#print axioms blockMonomial_nilpotent

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
