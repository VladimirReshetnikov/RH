import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeChart
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneLinear
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartMap

/-! # All four lattice coordinates respect the coefficient algebra -/

set_option autoImplicit false
set_option maxHeartbeats 1150000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockAlgebraDeterminant (isBlockAlgMat subst_isBlockAlgMat isBlockAlgMat_id
  isBlockAlgMat_zero isBlockAlgMat_matMul isBlockAlgMat_congr_dims)
open RationalBlockMatrices (subst_hcatMat)
open RationalBlockPartitions (upper lower subst_upper subst_lower)
open RationalBlockRank (hcat_field)
open RationalBlockTriangular (subst_zeroMat)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (isRatAlg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E a A P g t h u : PTm n}

private theorem split_linear {i j x y d : PTm n} (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (ix : Γ ⊢[PRAAx] i*h ≐ x) (jy : Γ ⊢[PRAAx] j*h ≐ y) (dim : Γ ⊢[PRAAx] u*h ≐ d)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a (i+j) u h A) :
    Γ ⊢[PRAAx] isBlockAlgMat E a i u h (matMul (upper x y) A x (x+y) d) ⋏
      isBlockAlgMat E a j u h (matMul (lower x y) A y (x+y) d) := by
  have fst := hcat_field (isBlockAlgMat_id E a i h alg) (isBlockAlgMat_zero E a i j h)
  have snd := hcat_field (isBlockAlgMat_zero E a j i h) (isBlockAlgMat_id E a j h alg)
  have width : Γ ⊢[PRAAx] (i+j)*h ≐ i*h+j*h := by ipra_ring
  ipra_rw [← ix,← jy,← dim,← width] using [subst_isBlockAlgMat,subst_matMul,subst_upper,subst_lower]
  exact .andI (isBlockAlgMat_matMul alg fst lin) (isBlockAlgMat_matMul alg snd lin)

theorem rows_linear (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (mid : Γ ⊢[PRAAx] isBlockAlgMat E a (g+one) (g+one) h A) :
    Γ ⊢[PRAAx] (rows A (g*h) h (t*h)).linear E a g t u h := by
  have X := hcat_field mid (isBlockAlgMat_zero E a (g+one) (t+t) h)
  have Y := hcat_field (isBlockAlgMat_zero E a (t+t) (g+one) h) (isBlockAlgMat_id E a (t+t) h alg)
  have k : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  have b : Γ ⊢[PRAAx] (t+t)*h ≐ t*h+t*h := by ipra_ring
  have d : Γ ⊢[PRAAx] u*h ≐ g*h+h+(t*h+t*h) := by ipra_rw [size]; ipra_ring
  have pair := Prf.andI X Y
  ipra_rw [k,b,← size] at pair using [subst_isBlockAlgMat,subst_hcatMat,subst_identityMat,subst_zeroMat]
  have pos := split_linear alg (.eqRefl _) (one_mul h) d pair.andE₁
  exact .andI pos.andE₁ (.andI pos.andE₂ (split_linear alg (.eqRefl _) (.eqRefl _) d pair.andE₂))

theorem coordinates_linear (N : PTm n) (alg : Γ ⊢[PRAAx] isRatAlg E a h)
    (pos : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] u ≐ g+one+(t+t))
    (lin : Γ ⊢[PRAAx] isBlockAlgMat E a one one h P) :
    Γ ⊢[PRAAx] (coordinates P N g t h).linear E a g t u h :=
  rows_linear alg size (middle_linear N alg pos lin)

#print axioms rows_linear
#print axioms coordinates_linear

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
