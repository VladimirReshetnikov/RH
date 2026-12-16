import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairingKernel

/-! # A multiple in a small quadratic ball

A nonzero quotient of squared length at least one gives a lower bound
on the squared length of a multiple. This works for rational vectors
in any metric for which the given lower bound holds. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

namespace LeanProofs.IPRA.Analysis.RationalLatticeBox

open_ipra
open GaussianRationalSyntheticBounds (natCode natCode_multiply natCode_nonnegative)
open RationalArgmin (rationalLE rationalLE_congr)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalLocalInversion (scaleMat)
open RationalPositiveDefiniteInverse (quadForm)
open RationalOrthogonalBasis (vecZero le_of_natCode_le)
open RationalArithmetic (multiply multiply_monotone)
open RationalAlgebra (multiply_congr)
open RationalBlockTriangular (zeroMat matMul_zero_right)
open RationalDivision (rationalEq_refl rationalEq_of_eq rationalEq_trans)
open RationalKernelProduct (scalar_rows)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_scale_basis)
open RationalLocalInversion (scaleMat_congr_matEq scaleMat_at)
open RationalMetricPairing (matEq_of_matSub_zero)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (rationalLE_of_rationalEq_left)
open private matEq_zeroMat_of_vecZero from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)} {G X Y Z W m T q : PTm n}

theorem scaled_lower (e : Γ ⊢[PRAAx] matEq W (scaleMat (natCode q) Z m one) m one)
    (lo : Γ ⊢[PRAAx] rationalLE (natCode one) (quadForm G Z m))
    (hi : Γ ⊢[PRAAx] rationalLE (quadForm G W m) (natCode T)) :
    Γ ⊢[PRAAx] le (q*q) T := by
  have gram := matEq_trans (metricGram_congr_matEq (matEq_refl G m m) e)
    (metricGram_scale_basis G (natCode q) Z m one)
  have unit : Γ ⊢[PRAAx] lt zero one := le_refl _
  have cell := matEq_at gram unit unit
  have convert := (scaleMat_at (multiply (natCode q) (natCode q)) (metricGram G Z m one) one one zero zero unit unit).eqTrans
    (multiply_congr (natCode_multiply q q) (.eqRefl (quadForm G Z m)))
  have cap := rationalLE_of_rationalEq_left (rationalEq_trans cell (rationalEq_of_eq convert)) hi
  have bound := multiply_monotone (natCode (q*q)) _ _ (natCode_nonnegative _) lo
  have h := RationalArgmin.transitive bound cap
  have em : Γ ⊢[PRAAx] (q*q)*one ≐ q*q := by ipra_ring
  ipra_rw [natCode_multiply,em] at h using [RationalArgmin.subst_rationalLE,GaussianRationalSyntheticBounds.subst_natCode]
  exact le_of_natCode_le h

theorem small_multiple (e : Γ ⊢[PRAAx] matEq (matSub X Y m one) (scaleMat (natCode q) Z m one) m one)
    (gap : Γ ⊢[PRAAx] vecZero Z m ⋎ rationalLE (natCode one) (quadForm G Z m))
    (cap : Γ ⊢[PRAAx] rationalLE (quadForm G (matSub X Y m one) m) (natCode T))
    (small : Γ ⊢[PRAAx] lt T (q*q)) :
    Γ ⊢[PRAAx] matEq X Y m one := by
  ipra_rcases gap as vanishes | large with [e,cap,small]
  · have z := matEq_zeroMat_of_vecZero vanishes
    have eq := matEq_trans e (scaleMat_congr_matEq (rationalEq_refl _) z)
    exact matEq_of_matSub_zero (matEq_trans eq
      (matEq_trans (matEq_symm (scalar_rows q _ one m)) (matMul_zero_right m m one _)))
  exact lt_irrefl T _ (le_trans small (scaled_lower e large cap))

#print axioms scaled_lower
#print axioms small_multiple

end LeanProofs.IPRA.Analysis.RationalLatticeBox
