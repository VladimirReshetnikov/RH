import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianCompressionRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrbitEmbedding

/-! # Restrict Gaussian compression comparisons to an invariant subspace

The source stays fixed. Both the Gram operator and each translated
pairing agree with the ones computed after the embedding. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open RationalKroneckerProduct (matKron_id)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalProjectedEnergy
open RationalRealification (doubleMetric subst_doubleMetric)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {V R U : PTm 2}
  {K G A B J W m k l s N v u r : PTm n}

theorem compressionRows_of_embedding
    (ks : Γ ⊢[PRAAx] symmetric K k) (kp : Γ ⊢[PRAAx] positivePivots K k)
    (gram : Γ ⊢[PRAAx] matEq (metricGram G J l k) K k k)
    (a : Γ ⊢[PRAAx] matEq (matMul J A l k (s*two)) B l (s*two))
    (comm : Γ ⊢[PRAAx] intertwines V R J N l k v r)
    (rows : Γ ⊢[PRAAx] compressionRows R U G B W l m s N r u) :
    Γ ⊢[PRAAx] compressionRows V U K A W k m s N v u := by
  unfold compressionRows
  ipra_enter [hi] with [ks,kp,gram,a,comm,rows] using [subst_symmetric,subst_positivePivots,
    subst_matEq,subst_metricGram,subst_matMul,subst_intertwines,subst_compressionRows,subst_compressionRow]
  have eq := adjoint_pair_of_embedding (sourceMetric (Syn.shift s)) ks kp gram a
    (map_translate a (intertwines_at comm hi))
  unfold compressionRow
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) (matEq_trans (matEq_symm eq) ?_)
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (compressionRows_at rows hi)

theorem repeated_rows (U : PTm 2) (W m s N u : PTm n) :
    Γ ⊢[PRAAx] compressionRows (repeatAction U) U (doubleMetric (identityMat m) m)
      (realified W m s) W (m*two) m s N (repeatData m two u) u := by
  unfold compressionRows
  ipra_enter [hi] using [subst_compressionRow,subst_doubleMetric,subst_identityMat,subst_realified,
    subst_repeatData]
  dsimp only [compressionRow]
  ipra_rw [repeatAction_at] using [subst_matEq,subst_matMul]
  exact compressed_realified _ _ _ _ _

theorem repeated_gram (W m s : PTm n) :
    Γ ⊢[PRAAx] matEq (gramOp (doubleMetric (identityMat m) m) (sourceMetric s)
      (realified W m s) (m*two) (s*two))
      (realified (compressed (identityMat m) W (identityMat m) m s) s s) (s*two) (s*two) := by
  refine matEq_trans ?_ (compressed_realified _ _ _ _ _)
  refine matMul_congr_left _ _ _ _ (matEq_symm ?_)
  exact matEq_trans (matMul_congr_right _ _ _ _ (matKron_id m two)) (matMul_id_right _ _ _)

#print axioms compressionRows_of_embedding
#print axioms repeated_rows
#print axioms repeated_gram

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
