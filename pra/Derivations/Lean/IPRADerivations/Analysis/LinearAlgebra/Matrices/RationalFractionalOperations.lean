import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFractionalProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTranspose
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalPowerDifference

/-! # Fractional entry bounds under transpose, left multiplication and addition

An integral bound on the left factor preserves the denominator
of the right factor. A single precision can thus control both the
sampled values and an approximate left inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra

open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianRationalMetric (subst_bounded)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open RationalBlockTriangular (matAdd subst_matAdd matAdd_at)
open RationalGaussianEmbedding (embed_add subst_embed)
open RationalMatrixTranspose (transpose_matMul transpose_transpose)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A E m b k H B T : PTm n}

theorem smallEntries_transpose (h : Γ ⊢[PRAAx] smallEntries A m k B T) :
    Γ ⊢[PRAAx] smallEntries (transpose A m k) k m B T := by
  unfold smallEntries smallRow
  ipra_enter [hi,hj] with [h] using [subst_smallEntries,subst_transpose,subst_cell,subst_embed,
    subst_bounded]
  ipra_rw [transpose_lookup _ _ _ _ _ hi hj] using [subst_bounded,subst_embed]
  exact smallEntries_at h hj hi

theorem smallEntries_left_mul (ht : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] smallEntries A m b H one) (he : Γ ⊢[PRAAx] smallEntries E b k B T) :
    Γ ⊢[PRAAx] smallEntries (matMul A E m b k) m k (b*(B*H)) T := by
  have h := smallEntries_mul ht (smallEntries_transpose he) (smallEntries_transpose ha)
  have tr := smallEntries_congr (matEq_symm (transpose_matMul A E m b k)) h
  exact smallEntries_congr (transpose_transpose _ m k) (smallEntries_transpose tr)

theorem smallEntries_add (ht : Γ ⊢[PRAAx] le one T)
    (ha : Γ ⊢[PRAAx] smallEntries A m k H T) (he : Γ ⊢[PRAAx] smallEntries E m k B T) :
    Γ ⊢[PRAAx] smallEntries (matAdd A E m k) m k (H+B) T := by
  unfold smallEntries smallRow
  ipra_enter [hi,hj] with [ht,ha,he] using [subst_smallEntries,subst_matAdd,subst_cell,
    subst_embed,subst_bounded]
  ipra_rw [matAdd_at _ _ _ _ _ _ hi hj,embed_add _ _] using [subst_bounded,subst_embed]
  exact bounded_sum_same _ _ _ _ _ ht (smallEntries_at ha hi hj) (smallEntries_at he hi hj)

#print axioms smallEntries_transpose
#print axioms smallEntries_left_mul
#print axioms smallEntries_add

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
