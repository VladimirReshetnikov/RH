import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelTail

/-! # Images of the isotropic generators in the two projections

A projection of the form P X sends the second block of the source
pair back to the image of the standard columns under P. Thus a
projection killing those columns only needs a target expansion
on the first block. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 13500

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (hcatMat subMat)
open RationalBlockTriangular (zeroMat matNeg matNeg_congr_matEq matEq_hcatMat matMul_zero_right)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalIntegralBlocks (integerRect subst_integerRect integer_hcat integer_mul integer_neg)
open RationalKernelTail (integer_submatrix)
open RationalLocalDefect (matMul_subMat_cols)
open RationalLocalExceptional (matMul_neg_right)
open RationalLocalLattice (matEq_subMat_zero matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMetricPairing (inverse_image)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X p h r d P t Y k V : PTm n}

def standardColumns (p h r d : PTm n) :=
  matNeg (subMat (inclusions p h r) zero zero d r) d r

theorem source_integral (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (ix : Γ ⊢[PRAAx] integerMatrix (ratInv X d) d) :
    Γ ⊢[PRAAx] integerRect (standardColumns p h r d) d r ⋏ integerRect (sourcePair X p h r d) d (r+r) := by
  have inc : Γ ⊢[PRAAx] integerRect (inclusions p h r) d (r+h) := by
    ipra_rw [dim] using [subst_integerRect]
    exact inclusions_integral p h r
  have rows := le_congr (zero_add (Γ := Γ) d).eqSymm (.eqRefl _) (le_refl d)
  have cols := le_congr (zero_add (Γ := Γ) r).eqSymm (.eqRefl _) (le_add_right r h)
  have std := integer_neg (integer_submatrix rows cols inc)
  exact .andI std (integer_hcat std (integer_neg (integer_submatrix rows cols (integer_mul ix inc))))

theorem restore_standard (p h r : PTm n) (nx : Γ ⊢[PRAAx] nonzero (determinant X d)) :
    let Z := matNeg (subMat (sourceColumns X p h r d) zero zero d r) d r
    Γ ⊢[PRAAx] matEq (matMul X Z d d r) (standardColumns p h r d) d r := by
  have cols := le_congr (zero_add (Γ := Γ) r).eqSymm (.eqRefl _) (le_add_right r h)
  have eq := inverse_image (inclusions p h r) (r+h) nx
  exact matEq_trans (matMul_neg_right X _ d d r) (matNeg_congr_matEq
    (matEq_trans (matMul_subMat_cols _ _ _ _ _ _ _ cols)
      (matEq_subMat_zero (le_refl d) (le_add_right r h) eq)))

theorem source_image (nx : Γ ⊢[PRAAx] nonzero (determinant X d))
    (kill : Γ ⊢[PRAAx] matEq (matMul P (standardColumns p h r d) t d r) (zeroMat t r) t r)
    (first : Γ ⊢[PRAAx] matEq (matMul (matMul P X t d d) (standardColumns p h r d) t d r)
      (matMul Y V t k r) t r) :
    Γ ⊢[PRAAx] matEq (matMul (matMul P X t d d) (sourcePair X p h r d) t d (r+r))
      (matMul Y (hcatMat V (zeroMat k r) k r r) t k (r+r)) t (r+r) := by
  let Z := matNeg (subMat (sourceColumns X p h r d) zero zero d r) d r
  have second := matEq_trans (matMul_assoc P X Z t d d r)
    (matEq_trans (matMul_congr_right _ _ _ _ (restore_standard p h r nx))
      (matEq_trans kill (matEq_symm (matMul_zero_right t k r Y))))
  exact matEq_trans (matMul_hcat_right _ _ _ _ _ _ _)
    (matEq_trans (matEq_hcatMat first second) (matEq_symm (matMul_hcat_right _ _ _ _ _ _ _)))

#print axioms source_integral
#print axioms source_image

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
