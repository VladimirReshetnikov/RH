import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockCharacteristic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockTranslation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScalarMatrixPower

/-! # A linear power over a field in its regular representation

Test det(T I − A) = (T + Z)^m at T = t I − Z on the rational
interpolation grid. The input and the shift are field matrices.
The conclusion is nilpotence of the translated rational action,
without any restriction on the coordinate denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 1510000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalCharacteristicVariation

open_ipra


open GaussianPolynomialLowPrefix (evaluate_congr)
open GaussianRationalCharacteristicPolynomial (polynomial subst_polynomial)
open GaussianRationalGridCoefficientEquality (gridEqual)
open GaussianRationalHorner (subst_evaluate)
open GaussianRationalPowerMinusOne (monomial subst_monomial)
open RationalBivariateGridCoefficients (gridPoint subst_gridPoint grid_point_embedding)
open RationalBlockAlgebraDeterminant (blockAlgDet subst_blockAlgDet isRatField subst_isRatField
  isRatField_comm isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_matKron isBlockAlgMat_add
  isBlockAlgMat_congr_matEq)
open RationalBlockTriangular (matAdd subst_matAdd zeroMat)
open RationalCyclicAction (power subst_power)
open RationalMatrixAlgebra (matEq subst_matEq identityMat matEq_symm matEq_trans)
open RationalMatrixScaling (pencilAt_shift_power)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open RationalStarAlgebraTraceForm (inRegAlg subst_inRegAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E u h m A Z i : PTm n}

def fieldPowerAt (A Z m h T : PTm n) :=
  matEq (blockAlgDet (fieldPencil A T m h) m h) (power (matAdd T Z h h) h m) h h

ipra_subst fieldPowerAt [subst_matEq,subst_blockAlgDet,subst_fieldPencil,subst_power,subst_matAdd]

def fieldPowerGrid (A Z m h : PTm n) :=
  Fm.all (le (var 0) (Syn.shift m * Syn.shift h) ⟶
    fieldPowerAt (Syn.shift A) (Syn.shift Z) (Syn.shift m) (Syn.shift h)
      (pencilAt (Syn.shift Z) (Syn.shift h) (gridPoint (var 0))))

ipra_subst fieldPowerGrid [Syn.subst_shift,Syn.shift_subst,subst_fieldPowerAt,subst_pencilAt,subst_gridPoint]

theorem fieldPowerGrid_at (obs : Γ ⊢[PRAAx] fieldPowerGrid A Z m h)
    (hi : Γ ⊢[PRAAx] le i (m*h)) :
    Γ ⊢[PRAAx] fieldPowerAt A Z m h (pencilAt Z h (gridPoint i)) := by
  ipra_elim obs at i with [hi] using [fieldPowerGrid,subst_fieldPowerAt,subst_pencilAt,subst_gridPoint]

theorem blockTranslate_mem (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A)
    (hz : Γ ⊢[PRAAx] inRegAlg E u h Z) :
    Γ ⊢[PRAAx] isBlockAlgMat E u m m h (blockTranslate A Z m h) :=
  isBlockAlgMat_add ha (isBlockAlgMat_matKron (identityMat m) Z E u m m h hz)

theorem fieldPower_monomial (field : Γ ⊢[PRAAx] isRatField E u h) (hh : Γ ⊢[PRAAx] le one h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (hz : Γ ⊢[PRAAx] inRegAlg E u h Z)
    (obs : Γ ⊢[PRAAx] fieldPowerGrid A Z m h) :
    Γ ⊢[PRAAx] gridEqual (polynomial (matrix (blockTranslate A Z m h) (m*h) (m*h)) (m*h))
      (monomial (m*h)) (m*h) := by
  have mem := blockTranslate_mem ha hz
  unfold gridEqual
  ipra_enter [hi] with [field,hh,mem,obs] using [subst_isRatField,subst_isBlockAlgMat,
    subst_blockTranslate,subst_fieldPowerGrid,subst_evaluate,subst_polynomial,subst_matrix,
    subst_monomial,GaussianRationalFiniteGridIdentity.subst_gridPoint]
  ipra_scope j sh Δ shifting [A,Z,m,h]
  have eq := fieldPencil_translate (Γ := Δ) A' Z' m' h' (gridPoint j)
  have hp := isBlockAlgMat_congr_matEq (matEq_symm eq)
    (block_pencil (gridPoint j) (isRatField_comm field).andE₁ mem)
  have value := matEq_trans (fieldPowerGrid_at obs hi) (pencilAt_shift_power Z' h' (gridPoint j) m')
  exact ipra_chain [← evaluate_congr (grid_point_embedding j),
    blockMonomial_value_of_eq field hh hp eq value,evaluate_congr (grid_point_embedding j)]

theorem fieldPower_nilpotent (field : Γ ⊢[PRAAx] isRatField E u h) (hh : Γ ⊢[PRAAx] le one h)
    (ha : Γ ⊢[PRAAx] isBlockAlgMat E u m m h A) (hz : Γ ⊢[PRAAx] inRegAlg E u h Z)
    (obs : Γ ⊢[PRAAx] fieldPowerGrid A Z m h) :
    Γ ⊢[PRAAx] matEq (power (blockTranslate A Z m h) (m*h) (m*h)) (zeroMat (m*h) (m*h)) (m*h) (m*h) :=
  nilpotent_of_monomial (fieldPower_monomial field hh ha hz obs)

#print axioms fieldPowerGrid_at
#print axioms blockTranslate_mem
#print axioms fieldPower_monomial
#print axioms fieldPower_nilpotent

end LeanProofs.IPRA.Analysis.RationalCharacteristicVariation
