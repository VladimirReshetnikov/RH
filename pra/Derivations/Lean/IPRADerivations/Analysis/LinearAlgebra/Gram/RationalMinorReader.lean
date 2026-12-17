import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalRestrictedMinor
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSeparatedRanks

/-! # Read the initial columns using a nonsingular leading minor

Ignore the final h input coordinates of a bordered form. The initial
j columns of the resulting rectangular matrix have a left inverse
obtained from the leading j by j minor of the original form. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalBorderedColumns

open_ipra
open RationalBlockPartitions (upper)
open RationalMatrixAlgebra
open RationalMetricGraph (columnIndex)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_left)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M j k h : PTm n}

def unborderedColumns (M r h : PTm n) := matMul M (initial r h) (r+h) (r+h) r

def initialIndex (M j k h : PTm n) :=
  columnIndex (unborderedColumns M (j+k) h) (initial j k) (j+k+h) (j+k) j

def minorReader (M j k h : PTm n) :=
  matMul (ratInv (minorBlock M j k h) j)
    (matMul (upper j k) (upper (j+k) h) j (j+k) (j+k+h)) j j (j+k+h)

theorem read_minor (nz : Γ ⊢[PRAAx] nonzero (determinant (minorBlock M j k h) j)) :
    let A := unborderedColumns M (j+k) h
    Γ ⊢[PRAAx] matEq (matMul (minorReader M j k h)
      (matMul A (initial j k) (j+k+h) (j+k) j) j (j+k+h) j) (identityMat j) j j := by
  intro A
  let U := upper (j+k) h
  let V := upper j k
  have drop := matEq_trans (matMul_assoc (Γ := Γ) V U
      (matMul A (initial j k) (j+k+h) (j+k) j) j (j+k) (j+k+h) j)
    (matMul_congr_right V _ _ _ (matEq_symm (matMul_assoc U A (initial j k) (j+k) (j+k+h) (j+k) j)))
  exact matEq_trans (matMul_assoc _ _ _ j j (j+k+h) j)
    (matEq_trans (matMul_congr_right _ _ _ _ drop) (ratInv_mul_left _ j nz))

#print axioms read_minor

end LeanProofs.IPRA.Analysis.RationalBorderedColumns
