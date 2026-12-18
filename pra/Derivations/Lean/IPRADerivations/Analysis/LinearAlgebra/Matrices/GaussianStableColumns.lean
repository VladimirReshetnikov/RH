import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianOrthonormal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInvariantSubspace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Isometric compression to a stable Gaussian column space

The Gram equation gives a left inverse. Commutation of the range
projector with the doubled action then gives the intertwining
identity, so the compressed action preserves the source metric. -/

set_option autoImplicit false
set_option maxHeartbeats 1020000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open RationalCyclicAction (commutes subst_commutes)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (induced_left_inverse)
open RationalInvariantSubspace (intertwine)
open RationalKroneckerProduct (matKron subst_matKron symmetric_matKron isMetricIsometry_matKron)
open RationalLiftChainExchange (metricGram_congr_matEq metricGram_id_basis)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricTraceInequalities (isMetricIsometry)
open RationalPositiveDefiniteEquivalence (positivePivots_matKron)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W m s U : PTm n}

def columnGram (W m s : PTm n) :=
  let k := s*two
  matEq (metricGram (sourceMetric m) (realified W m s) (m*two) k) (sourceMetric s) k k

def rangeProjector (W m s : PTm n) :=
  matMul (realified W m s) (sourceAdjoint (identityMat m) W m s) (m*two) (s*two) (m*two)

def stableColumns (W m s U : PTm n) :=
  commutes (rangeProjector W m s) (matKron U (identityMat two) m m two two) (m*two)

ipra_subst columnGram [subst_matEq,subst_metricGram,subst_sourceMetric,subst_realified]
ipra_subst rangeProjector [subst_matMul,subst_realified,subst_sourceAdjoint,subst_identityMat]
ipra_subst stableColumns [subst_commutes,subst_rangeProjector,subst_matKron,subst_identityMat]

theorem orthonormal_of_gram (h : Γ ⊢[PRAAx] columnGram W m s) :
    Γ ⊢[PRAAx] orthonormal W m s :=
  induced_left_inverse _ _ _ _ _ (symmetric_positive_nonzero _ _
    (symmetric_matKron _ _ _ _ (sym s) (sym two))
    (positivePivots_matKron _ _ _ _ (sym s) (pivots s) (sym two) (pivots two))) h

theorem compressed_intertwines (h : Γ ⊢[PRAAx] columnGram W m s)
    (stable : Γ ⊢[PRAAx] stableColumns W m s U) :
    let A := realified W m s
    let V := realified (compressed (identityMat m) W U m s) s s
    let B := matKron U (identityMat two) m m two two
    Γ ⊢[PRAAx] matEq (matMul A V (m*two) (s*two) (s*two)) (matMul B A (m*two) (m*two) (s*two))
      (m*two) (s*two) := by
  intro A V B
  have fixed : Γ ⊢[PRAAx] matEq (matMul (rangeProjector W m s) A (m*two) (m*two) (s*two))
      A (m*two) (s*two) :=
    matEq_trans (matMul_assoc _ _ _ _ _ _ _)
      (matEq_trans (matMul_congr_right A _ _ _ (orthonormal_of_gram h)) (matMul_id_right _ _ _))
  refine matEq_trans (matMul_congr_right A _ _ _ ?_) (intertwine (matEq_refl _ _ _) fixed stable)
  exact matEq_trans (matEq_symm (compressed_realified _ _ _ _ _)) (matMul_assoc _ _ _ _ _ _ _)

theorem compression_orthonormal (h : Γ ⊢[PRAAx] columnGram W m s)
    (stable : Γ ⊢[PRAAx] stableColumns W m s U)
    (iso : Γ ⊢[PRAAx] isMetricIsometry (identityMat m) U m) :
    Γ ⊢[PRAAx] orthonormal (compressed (identityMat m) W U m s) s s := by
  have both := isMetricIsometry_matKron _ _ _ _ _ _ iso (metricGram_id_basis (identityMat two) two)
  have keep := RationalInvariantSubspace.isometry_of_intertwine (compressed_intertwines h stable) both
  apply orthonormal_of_gram
  exact matEq_trans (metricGram_congr_matEq (matEq_symm h) (matEq_refl _ _ _))
    (matEq_trans keep h)

#print axioms orthonormal_of_gram
#print axioms compressed_intertwines
#print axioms compression_orthonormal

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
