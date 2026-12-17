import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalUnimodularGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderShift

/-! # Ambient determinant after a rational correction

Only the uncorrected basis and its inverse need to be integral.
The bottom correction can have arbitrary denominators. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open RationalAbsoluteProduct (abs_congr abs_mul)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockMatrices (blockDiagMat hcatMat vcatMat determinant_blockDiag)
open RationalBlockTriangular (zeroMat)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_multiply_congr)
open RationalGramFactors (disc subst_disc)
open RationalMatrixAlgebra
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalUnimodularGram (abs_gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem ambient (H W L b r : PTm n)
    (size : Γ ⊢[PRAAx] r ≐ b)
    (iw : Γ ⊢[PRAAx] integerMatrix W b) (il : Γ ⊢[PRAAx] integerMatrix L b)
    (inv : Γ ⊢[PRAAx] matEq (matMul W L b r b) (identityMat b) b b) :
    Γ ⊢[PRAAx] rationalEq (scalarAbs (disc H W b r)) (scalarAbs (determinant H b)) := by
  ipra_rw [size] at inv using [subst_matEq,subst_matMul]
  ipra_rw [size] using [subst_rationalEq,GaussianRationalL1.subst_scalarAbs,subst_disc]
  exact abs_gram H W L b iw il inv

def uncorrected (A V b p q m : PTm n) :=
  hcatMat (frame A b p q) (lift V b m q) (b+q) (p+q) m

theorem ambient_product (J C A V S L b p q m e w : PTm n)
    (size : Γ ⊢[PRAAx] p+q+m ≐ b+q)
    (iw : Γ ⊢[PRAAx] integerMatrix (uncorrected A V b p q m) (b+q))
    (il : Γ ⊢[PRAAx] integerMatrix L (b+q))
    (inv : Γ ⊢[PRAAx] matEq (matMul (uncorrected A V b p q m) L (b+q) (p+q+m) (b+q))
      (identityMat (b+q)) (b+q) (b+q))
    (volume : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant J b)) (natCode e))
    (hw : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant C q)) (natCode w)) :
    let H := blockDiagMat J C b q
    let Y := vcatMat V S b q m
    Γ ⊢[PRAAx] rationalEq (scalarAbs
      (disc H (hcatMat (frame A b p q) Y (b+q) (p+q) m) (b+q) (p+q+m))) (natCode (e*w)) := by
  intro H Y
  have gram := RationalShearInverse.gram H (frame A b p q) (lift V b m q) Y
    (vcatMat (zeroMat p m) S p q m) (b+q) (p+q) m (shift (Γ := Γ) A V S b p q m)
  have base := ambient H _ L _ _ size iw il inv
  have block := abs_congr (determinant_blockDiag (Γ := Γ) J C b q)
  refine rationalEq_trans (abs_congr gram) (rationalEq_trans base (rationalEq_trans block ?_))
  refine rationalEq_trans (abs_mul _ _) (rationalEq_trans (rationalEq_multiply_congr volume hw) ?_)
  exact rationalEq_of_eq (natCode_multiply e w)

theorem ambient_border (J C A V S L b p q m w : PTm n)
    (size : Γ ⊢[PRAAx] p+q+m ≐ b+q)
    (iw : Γ ⊢[PRAAx] integerMatrix (uncorrected A V b p q m) (b+q))
    (il : Γ ⊢[PRAAx] integerMatrix L (b+q))
    (inv : Γ ⊢[PRAAx] matEq (matMul (uncorrected A V b p q m) L (b+q) (p+q+m) (b+q))
      (identityMat (b+q)) (b+q) (b+q))
    (unit : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant J b)) (natCode one))
    (hw : Γ ⊢[PRAAx] rationalEq (scalarAbs (determinant C q)) (natCode w)) :
    let H := blockDiagMat J C b q
    let Y := vcatMat V S b q m
    Γ ⊢[PRAAx] rationalEq (scalarAbs
      (disc H (hcatMat (frame A b p q) Y (b+q) (p+q) m) (b+q) (p+q+m))) (natCode w) := by
  have eq := ambient_product J C A V S L b p q m one w size iw il inv unit hw
  exact rationalEq_trans eq (rationalEq_of_eq (GaussianRationalSyntheticBounds.natCode_congr (one_mul w)))

#print axioms ambient_product
#print axioms ambient_border

end LeanProofs.IPRA.Analysis.RationalBorderMetric
