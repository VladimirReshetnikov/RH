import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderComplement

/-! # Discriminant bound from a bordered Gram determinant

Retain the absolute ambient determinant in the exact identity.
The border appears once in the pairing and in the ambient determinant. The corrected
columns turn these identities into the estimate for the smaller
metric. Only the uncorrected completion must be unimodular. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode)
open PairedDiscriminants (magnitude)
open RationalAbsoluteProduct (abs_congr)
open RationalArgmin (rationalEq)
open RationalBlockMatrices (blockDiagMat vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_trans)
open RationalJacobi (complementary index_identity unit_bound)
open RationalMatrixAlgebra
open RationalMetricPairing (pairing)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem border_identity (J C W P A V L R b p q m e f w i : PTm n)
    (sj : Γ ⊢[PRAAx] symmetric J b) (sc : Γ ⊢[PRAAx] symmetric C q)
    (hf : Γ ⊢[PRAAx] le one f) (pos : Γ ⊢[PRAAx] le one w)
    (size : Γ ⊢[PRAAx] p+q+m ≐ b+q)
    (iw : Γ ⊢[PRAAx] integerMatrix (uncorrected A V b p q m) (b+q))
    (il : Γ ⊢[PRAAx] integerMatrix L (b+q))
    (inv : Γ ⊢[PRAAx] matEq (matMul (uncorrected A V b p q m) L (b+q) (p+q+m) (b+q))
      (identityMat (b+q)) (b+q) (b+q))
    (volume : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant J b)) (natCode e))
    (hw : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant C q)) (natCode w))
    (orth : Γ ⊢[PRAAx] matEq (cross J W V b p m) (zeroMat p m) p m)
    (hi : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (pairing J W A b p) p)) (natCode i))
    (hg : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (bordered J C W P b p q) (p+q)))
      (natCode f))
    (hr : Γ ⊢[PRAAx] matEq (reduced J C P V b q m) R m m) :
    Γ ⊢[PRAAx] pw i two*w*magnitude (determinant R m) ≐ f*e*denominatorOf (determinant R m) := by
  let H := blockDiagMat J C b q
  let S := correction J C P V b q m
  let Y := corrected J C P V b q m
  let Z := extend W P b p q
  let B := frame A b p q
  have nz := nonzero_of_abs pos hw
  have left := orthogonal J C W P V b p q m orth nz
  have right := RationalShearInverse.inverse B (lift V b m q) Y
    (vcatMat (zeroMat p m) S p q m) L (b+q) (p+q) m (shift A V S b p q m) inv
  have gram := determinant_congr_matEq _ _ _ (border_gram (Γ := Γ) J C W P b p q)
  have main := rationalEq_trans (abs_congr gram) hg
  have g := nonzero_of_abs hf main
  have jac := complementary H B Y Z _ (b+q) (p+q) m (symmetric_block J C b q sj sc) left right g
  have pair := border_index J C W P A b p q i w hi hw
  have whole := ambient_product J C A V S L b p q m e w size iw il inv volume hw
  have val := determinant_congr_matEq _ R m (matEq_trans (correction_gram J C P V b q m sc nz) hr)
  exact index_identity jac pair main whole val pos

theorem border_bound (J C W P A V L R b p q m d w i t : PTm n)
    (sj : Γ ⊢[PRAAx] symmetric J b) (sc : Γ ⊢[PRAAx] symmetric C q)
    (hd : Γ ⊢[PRAAx] le one d) (pos : Γ ⊢[PRAAx] le one w)
    (size : Γ ⊢[PRAAx] p+q+m ≐ b+q)
    (iw : Γ ⊢[PRAAx] integerMatrix (uncorrected A V b p q m) (b+q))
    (il : Γ ⊢[PRAAx] integerMatrix L (b+q))
    (inv : Γ ⊢[PRAAx] matEq (matMul (uncorrected A V b p q m) L (b+q) (p+q+m) (b+q))
      (identityMat (b+q)) (b+q) (b+q))
    (unit : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant J b)) (natCode one))
    (hw : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant C q)) (natCode w))
    (orth : Γ ⊢[PRAAx] matEq (cross J W V b p m) (zeroMat p m) p m)
    (hi : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (pairing J W A b p) p)) (natCode i))
    (hg : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant (bordered J C W P b p q) (p+q)))
      (natCode (pw d two*w)))
    (hr : Γ ⊢[PRAAx] matEq (reduced J C P V b q m) R m m)
    (ht : Γ ⊢[PRAAx] le t i) :
    Γ ⊢[PRAAx] le (pw t two*magnitude (determinant R m)) (pw d two*denominatorOf (determinant R m)) := by
  have hf := Common.one_le_mul _ _ (pw_one_le hd two) pos
  exact unit_bound pos ht (border_identity J C W P A V L R b p q m one (pw d two*w) w i
    sj sc hf pos size iw il inv unit hw orth hi hg hr)

#print axioms border_identity
#print axioms border_bound

end LeanProofs.IPRA.Analysis.RationalBorderMetric
