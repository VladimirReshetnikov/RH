import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointDual
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCovering

/-! # Approximation by a point in the patched lattice

Round B⁻¹x in the pullback metric and return Bz in the original space.
The column is independent of the prime. Its coordinates in each local
basis are integral there, and its squared error is at most 2m(m+1)C. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (prime_two)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalArgmin (rationalLE)
open RationalDeterminantOrder (dualWitness dual_bounds)
open RationalDivision (rationalEq_trans)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalKroneckerProduct (symmetric_matKron)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram metricGram_symmetric
  matSub matSub_congr_matEq matMul_sub_right)
open RationalOrderLaws (rationalLE_of_rationalEq_left)
open RationalOrthogonalBasis (positivePivots_metricGram_of_leftInv)
open RationalPositiveDefiniteEquivalence (quadForm_metricGram symmetric_identityMat
  positivePivots_blockMetric)
open RationalPositiveDefiniteInverse (quadForm quadForm_congr_vec ratInv subst_ratInv
  ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero)
open RationalProjectionDual (metric)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (blockMetric subst_blockMetric isCommRatAlg)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p C r : PTm n}

namespace RationalCovering

variable {A B W m : PTm n}

def basisColumn (W B m x : PTm n) :=
  matMul B (approximate (metricGram W B m m) m (matMul (ratInv B m) x m m one)) m m one

ipra_subst basisColumn [subst_matMul,subst_approximate,subst_metricGram,subst_ratInv]

theorem basis_error (x : PTm n) (nz : Γ ⊢[PRAAx] nonzero (determinant B m))
    (hc : Γ ⊢[PRAAx] le one C) (g : Γ ⊢[PRAAx] metric (metricGram W B m m) m C) :
    Γ ⊢[PRAAx] rationalLE (quadForm W (matSub x (basisColumn W B m x) m one) m)
      (natCode (cost m C)) := by
  let y := matMul (ratInv B m) x m m one
  let z := approximate (metricGram W B m m) m y
  have eq := matEq_trans (matMul_sub_right B y z m m one)
    (matSub_congr_matEq (matMul_inverse_pair_left x one (ratInv_mul_right B m nz))
      (matEq_refl _ _ _))
  exact rationalLE_of_rationalEq_left (rationalEq_trans
    (quadForm_metricGram W B (matSub y z m one) m m) (quadForm_congr_vec eq))
    (covering y hc g).andE₂

/-- Any map taking the basis into the local integral lattice does so
for every column returned by the covering algorithm. -/
theorem basis_integral (x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (inside : Γ ⊢[PRAAx] integralRect p (matMul A B r m m) r m)
    (hc : Γ ⊢[PRAAx] le one C) (g : Γ ⊢[PRAAx] metric (metricGram W B m m) m C) :
    Γ ⊢[PRAAx] integralRect p (matMul A (basisColumn W B m x) r m one) r one := by
  have iz := (covering (matMul (ratInv B m) x m m one) hc g).andE₁
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (matEq_symm (matMul_assoc A B _ r m m one))
    (integralRect_matMul _ _ _ _ _ _ hp inside (integral_of_integer hp iz))

end RationalCovering

namespace RationalDoubleCoset

open RationalCovering (basisColumn subst_basisColumn basis_error basis_integral cost)

variable {L : PTm 2} {E a H U h D t X : PTm n}

def pointColumn (L : PTm 2) (H U h D t x : PTm n) :=
  basisColumn (blockMetric H U h) (pointBasis L (U*h) D t) (U*h) x

ipra_subst pointColumn [subst_basisColumn,subst_blockMetric,subst_pointBasis]

theorem point_metric (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) (sym : Γ ⊢[PRAAx] symmetric H h)
    (w : Γ ⊢[PRAAx] dualWitness H X h r C) (ix : Γ ⊢[PRAAx] integerRect X r h) :
    let m := U*h
    let G := metricGram (blockMetric H U h) (pointBasis L m D t) m m
    Γ ⊢[PRAAx] metric G m C := by
  have nz := (point_basis_at prime_two (valid_point f)).andE₁
  have sw := symmetric_matKron (identityMat U) H U h (symmetric_identityMat U) sym
  have pw := positivePivots_blockMetric H U h sym (dual_bounds sym w).andE₁
  exact .andI (metricGram_symmetric _ _ _ _ sw)
    (.andI (positivePivots_metricGram_of_leftInv _ _ _ _ _ sw pw (ratInv_mul_left _ _ nz))
      (point_dual alg f sym w ix))

theorem point_error (x : PTm n) (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) (sym : Γ ⊢[PRAAx] symmetric H h)
    (w : Γ ⊢[PRAAx] dualWitness H X h r C) (ix : Γ ⊢[PRAAx] integerRect X r h) :
    let m := U*h
    Γ ⊢[PRAAx] rationalLE
      (quadForm (blockMetric H U h) (matSub x (pointColumn L H U h D t x) m one) m)
      (natCode (cost m C)) :=
  basis_error x (point_basis_at prime_two (valid_point f)).andE₁ w.andE₁ (point_metric alg f sym w ix)

theorem point_integral (x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (alg : Γ ⊢[PRAAx] isCommRatAlg E a h)
    (f : Γ ⊢[PRAAx] isometricPoint L E a H U h D t) (sym : Γ ⊢[PRAAx] symmetric H h)
    (w : Γ ⊢[PRAAx] dualWitness H X h r C) (ix : Γ ⊢[PRAAx] integerRect X r h) :
    let m := U*h
    Γ ⊢[PRAAx] integralRect p
      (matMul (ratInv (point L p D m t) m) (pointColumn L H U h D t x) m m one) m one :=
  basis_integral x hp (point_basis_at hp (valid_point f)).andE₂.andE₁ w.andE₁
    (point_metric alg f sym w ix)

#print axioms subst_pointColumn
#print axioms RationalCovering.basis_error
#print axioms RationalCovering.basis_integral
#print axioms point_metric
#print axioms point_error
#print axioms point_integral

end RationalDoubleCoset
end LeanProofs.IPRA.Analysis
