import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderResidual
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderGram
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderAmbient

/-! # The corrected orthogonal family for a bordered form

Use the last graph coordinates to solve the orthogonality equations.
The Gram matrix of the solution has a correction involving the inverse
border, while the Gram matrix of the graph contains the border itself. -/

set_option autoImplicit false
set_option maxHeartbeats 680000

namespace LeanProofs.IPRA.Analysis.RationalBorderMetric

open_ipra
open GaussianRationalL1 (scalarAbs)
open GaussianRationalMetric (comparison_to_cleared)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open PairedDiscriminants (magnitude)
open RationalArgmin (rationalEq denominator_positive eq_le)
open RationalBlockMatrices (blockDiagMat hcatMat vcatMat)
open RationalBlockTriangular (zeroMat matAdd)
open RationalBorderPairing (orthogonal_hcat_left)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem nonzero_of_abs {x d : PTm n} (hd : Γ ⊢[PRAAx] le one d)
    (eq : Γ ⊢[PRAAx] rationalEq (scalarAbs x) (natCode d)) : Γ ⊢[PRAAx] nonzero x := by
  have den := denominator_positive (Γ := Γ) x
  have cmp := comparison_to_cleared _ _ d (magnitude x) one (denominatorOf x)
    (natCode_represents d) (normalize_preserves_value _ _ den)
    (eq_le (RationalDivision.rationalEq_symm eq))
  exact le_trans (Common.one_le_mul _ _ den hd)
    (le_congr (.eqRefl _) (Common.mul_one_right _) cmp)

def bordered (J C W P b p q : PTm n) :=
  matAdd (metricGram J (hcatMat W P b p q) b (p+q))
    (blockDiagMat (zeroMat p p) C p q) (p+q) (p+q)

def reduced (J C P V b q m : PTm n) :=
  matAdd (metricGram J V b m) (metricGram (ratInv C q) (cross J P V b q m) q m) m m

def corrected (J C P V b q m : PTm n) :=
  vcatMat V (correction J C P V b q m) b q m

theorem orthogonal (J C W P V b p q m : PTm n)
    (orth : Γ ⊢[PRAAx] matEq (cross J W V b p m) (zeroMat p m) p m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant C q)) :
    Γ ⊢[PRAAx] matEq (cross (blockDiagMat J C b q) (extend W P b p q)
      (corrected J C P V b q m) (b+q) (p+q) m) (zeroMat (p+q) m) (p+q) m := by
  let S := correction J C P V b q m
  have left := matEq_trans (lift_left J C W V S b q p m) orth
  have right := matEq_trans (graph_left J C P V S b q m) (correction_cancel J C P V b q m nz)
  exact orthogonal_hcat_left _ _ _ _ (b+q) p q m left right

#print axioms nonzero_of_abs
#print axioms orthogonal

end LeanProofs.IPRA.Analysis.RationalBorderMetric
