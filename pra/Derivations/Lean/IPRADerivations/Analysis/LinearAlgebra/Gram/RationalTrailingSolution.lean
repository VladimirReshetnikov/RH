import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTrailingMinor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTrailingCoordinate
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTrailingColumn
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalJacobiScalar

/-! # A vector with a prescribed last block as its image

Solve against the last block column scaled by the field determinant.
The norm of the last coordinate is the determinant of the preceding
rational principal block. Only the full matrix needs to be invertible. -/

set_option autoImplicit false
set_option maxHeartbeats 970000

namespace LeanProofs.IPRA.Analysis.RationalTrailingMinor

open_ipra
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply)
open RationalBlockAlgebraDeterminant (isRatField isBlockAlgMat blockAlgDetCoords
  determinant_eq_algNorm_blockAlgDet)
open RationalBlockMatrices (subMat vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalDivision (rationalEq_trans rationalEq_refl rationalEq_symm
  rationalEq_of_eq rationalEq_multiply_congr)
open RationalJacobiScalar (cancel_left)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open RationalStarAlgebraTraceForm (algCoords regRep algNorm)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {E a M Y D B A C p h t : PTm n}

theorem remove_det (nz : Γ ⊢[PRAAx] nonzero M)
    (eq : Γ ⊢[PRAAx] rationalEq M D)
    (prod : Γ ⊢[PRAAx] rationalEq (multiply M B) (multiply A D)) :
    Γ ⊢[PRAAx] rationalEq B A :=
  cancel_left nz (rationalEq_trans prod (rationalEq_trans
    (rationalEq_of_eq (multiply_commutative A D))
    (rationalEq_multiply_congr (rationalEq_symm eq) (rationalEq_refl _))))

def full (a M t h : PTm n) := blockAlgDetCoords a M (t+one) h

def columns (E a M t h : PTm n) :=
  let b := (t+one)*h
  matMul (ratInv M b) (vcatMat (zeroMat (t*h) h) (regRep E h (full a M t h)) (t*h) h h) b b h

def previous (E a M t h : PTm n) :=
  algCoords (subMat (columns E a M t h) (t*h) zero h h) a h

def vector (E a M t h : PTm n) := matMul (columns E a M t h) a (t*h+h) h one

theorem solve (field : Γ ⊢[PRAAx] isRatField E a h)
    (hh : Γ ⊢[PRAAx] le one h)
    (hm : Γ ⊢[PRAAx] isBlockAlgMat E a (t+one) (t+one) h M)
    (nz : Γ ⊢[PRAAx] nonzero (determinant M ((t+one)*h))) :
    let p := t*h
    let b := p+h
    let δ := full a M t h
    let ε := previous E a M t h
    let y := vector E a M t h
    Γ ⊢[PRAAx] matEq (matMul M y b b one) (vcatMat (zeroMat p one) δ p h one) b one ⋏
      matEq (subMat y p zero h one) ε h one ⋏
      rationalEq (algNorm E h δ) (determinant M ((t+one)*h)) ⋏
      rationalEq (algNorm E h ε) (determinant (subMat M zero zero p p) p) := by
  intro p b δ ε y
  let q := (t+one)*h
  let D := regRep E h δ
  let R := vcatMat (zeroMat p h) D p h h
  let Y := columns E a M t h
  have dim : Γ ⊢[PRAAx] q ≐ b := by unfold q b p; ipra_ring
  have image : Γ ⊢[PRAAx] matEq (matMul M Y q q h) R q h :=
    matEq_trans (matEq_symm (matMul_assoc M (ratInv M q) R q q q h))
      (matEq_trans (matMul_congr_left R q q h (ratInv_mul_right M q nz)) (matMul_id_left R q h))
  ipra_rw [dim] at image using [subst_matEq,subst_matMul]
  have coord := trailing_coordinate field hm nz δ
  have pair := trailing_column field.andE₁.andE₁ image coord
  have det := determinant_eq_algNorm_blockAlgDet E a M _ h field hh hm
  refine .andI pair.andE₁ (.andI pair.andE₂ (.andI (rationalEq_symm det) ?_))
  have prod := trailing_minor image
  have same := determinant_congr_matEq _ _ h coord
  refine rationalEq_trans (rationalEq_symm same) ?_
  have change := determinant_congr (Γ := Γ) (.eqRefl M) dim
  exact remove_det nz det (rationalEq_trans
    (rationalEq_multiply_congr (rationalEq_of_eq change) (rationalEq_refl _)) prod)

#print axioms solve

end LeanProofs.IPRA.Analysis.RationalTrailingMinor
