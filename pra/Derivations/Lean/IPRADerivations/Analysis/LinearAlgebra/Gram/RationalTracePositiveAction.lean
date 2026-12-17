import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneCorrection
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneLinear

/-! # Field linearity of a positive change in plane coordinates -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_id
  isBlockAlgMat_zero isBlockAlgMat_scale isBlockAlgMat_congr_dims isBlockAlgMat_matMul isBlockAlgMat_sub)
open RationalBlockMatrices (subst_hcatMat subst_blockDiagMat subst_vcatMat)
open RationalBlockRank (hcat_field stack_field blockDiag_field)
open RationalBlockTriangular (subst_zeroMat)
open RationalDivision (reciprocal)
open RationalLocalInversion (subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_matSub)
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a g t h A u : PTm n}

def positiveAction (A N g t h : PTm n) :=
  extendPositive A (correction A N (monus g one*h) (g*h) h) (g*h) h (t*h)

ipra_subst positiveAction [subst_extendPositive,subst_correction,PTm.subst_monus,one]

theorem last_linear (N : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h) (pos : Γ ⊢[PRAAx] le one g) :
    Γ ⊢[PRAAx] isBlockAlgMat E a one g h (lastPositive N (monus g one*h) h) := by
  have id := isBlockAlgMat_scale (reciprocal (natCode N)) (isBlockAlgMat_id E a one h alg)
  have row := hcat_field (isBlockAlgMat_zero E a one (monus g one) h) id
  ipra_rw [one_mul h] at row using [subst_isBlockAlgMat,subst_hcatMat,subst_zeroMat,
    subst_scaleMat,subst_identityMat]
  have rank := ((eq_add_of_le pos).eqTrans (add_comm _ _)).eqSymm
  exact isBlockAlgMat_congr_dims (.eqRefl _) rank (.eqRefl _) (.eqRefl _) row

theorem correction_linear (N : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (pos : Γ ⊢[PRAAx] le one g) (lin : Γ ⊢[PRAAx] isBlockAlgMat E a g g h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E a one g h (correction A N (monus g one*h) (g*h) h) := by
  have row := last_linear N alg pos
  have result := isBlockAlgMat_sub row (isBlockAlgMat_matMul alg row lin)
  ipra_rw [one_mul h] at result using [subst_isBlockAlgMat,subst_matSub,subst_matMul,subst_lastPositive]
  exact result

theorem positive_linear (N : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (pos : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a g g h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E a u u h (positiveAction A N g t h) := by
  have left := hcat_field lin (isBlockAlgMat_zero E a g one h)
  have right := hcat_field (correction_linear N alg pos lin) (isBlockAlgMat_id E a one h alg)
  have full := blockDiag_field (stack_field left right) (isBlockAlgMat_id E a (t+t) h alg)
  have b : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  have r : Γ ⊢[PRAAx] (t+t)*h ≐ t*h+t*h := by ipra_ring
  ipra_rw [b,r,one_mul h] at full using [subst_isBlockAlgMat,subst_blockDiagMat,subst_vcatMat,
    subst_hcatMat,subst_zeroMat,subst_identityMat,subst_correction]
  exact isBlockAlgMat_congr_dims size.eqSymm size.eqSymm (.eqRefl _) (.eqRefl _) full

theorem positive_preimage {N : PTm n} (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (nz : Γ ⊢[PRAAx] RationalPrimeValuation.nonzero
      (RationalScalarDeterminantGaussianEmbedding.determinant (positiveAction A N g t h) (u*h))) :
    Γ ⊢[PRAAx] integralPreimage (positiveAction A N g t h) g t u h :=
  extension_preimage size nz

#print axioms correction_linear
#print axioms positive_linear

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
