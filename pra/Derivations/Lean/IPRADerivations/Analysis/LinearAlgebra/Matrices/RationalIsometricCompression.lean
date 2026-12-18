import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInducedMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSingleOrbitSum

/-! # Compressions along a rectangular isometry

A map and any of its translates may be read in ambient coordinates.
Their adjoint pairing uses only the induced metric on the image. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 13000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricTraceInequalities (rectMetricAdjoint rectMetricAdjoint_mul
  rectMetricAdjoint_congr_matEq hsInner_congr_matEq)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero
  subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G H K J A B X Y m r s : PTm n}

theorem adjoint_pair_of_embedding (H : PTm n)
    (ks : Γ ⊢[PRAAx] symmetric K r) (kp : Γ ⊢[PRAAx] positivePivots K r)
    (gram : Γ ⊢[PRAAx] matEq (metricGram G J m r) K r r)
    (a : Γ ⊢[PRAAx] matEq (matMul J A m r s) B m s)
    (x : Γ ⊢[PRAAx] matEq (matMul J X m r s) Y m s) :
    Γ ⊢[PRAAx] matEq (matMul (rectMetricAdjoint G H B m s) Y s m s)
      (matMul (rectMetricAdjoint K H A r s) X s r s) s s := by
  let L := rectMetricAdjoint G K J m r
  let T := rectMetricAdjoint K H A r s
  have nz := symmetric_positive_nonzero K r ks kp
  have split := RationalIndependentColumns.induced_left_inverse G K J m r nz gram
  have read : Γ ⊢[PRAAx] matEq (matMul L Y r m s) X r s :=
    matEq_trans (matMul_congr_right L r m s (matEq_symm x))
      (matEq_trans (matEq_symm (matMul_assoc L J X r m r s))
        (matEq_trans (matMul_congr_left X r r s split) (matMul_id_left _ _ _)))
  have adj := matEq_trans (rectMetricAdjoint_congr_matEq (matEq_symm a))
    (rectMetricAdjoint_mul G K H J A m r s nz)
  exact matEq_trans (matMul_congr_left Y s m s adj)
    (matEq_trans (matMul_assoc T L Y s r m s) (matMul_congr_right T s r s read))

theorem map_translate
    (a : Γ ⊢[PRAAx] matEq (matMul J A m r s) B m s)
    (comm : Γ ⊢[PRAAx] matEq (matMul J X m r r) (matMul Y J m m r) m r) :
    Γ ⊢[PRAAx] matEq (matMul J (matMul X A r r s) m r s) (matMul Y B m m s) m s :=
  matEq_trans (matEq_symm (matMul_assoc J X A m r r s))
    (matEq_trans (matMul_congr_left A m r s comm)
      (matEq_trans (matMul_assoc Y J A m m r s) (matMul_congr_right Y m m s a)))

theorem orbit_term_of_embedding (U V : PTm 2) (y z g : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (gp : Γ ⊢[PRAAx] positivePivots G m)
    (ks : Γ ⊢[PRAAx] symmetric K r) (kp : Γ ⊢[PRAAx] positivePivots K r)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hp : Γ ⊢[PRAAx] positivePivots H s)
    (gram : Γ ⊢[PRAAx] matEq (metricGram G J m r) K r r)
    (a : Γ ⊢[PRAAx] matEq (matMul J A m r s) B m s)
    (comm : Γ ⊢[PRAAx] matEq (matMul J (inst2 U g y) m r r) (matMul (inst2 V g z) J m m r) m r) :
    Γ ⊢[PRAAx] inst2 (orbitTerm V) g (orbitData G H B m s z) ≐
      inst2 (orbitTerm U) g (orbitData K H A r s y) := by
  have eq := adjoint_pair_of_embedding H ks kp gram a (map_translate a comm)
  exact (orbit_term V B z g gs gp hs hp).eqTrans
    ((hsInner_congr_matEq eq eq).eqTrans (orbit_term U A y g ks kp hs hp).eqSymm)

#print axioms adjoint_pair_of_embedding
#print axioms orbit_term_of_embedding

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
