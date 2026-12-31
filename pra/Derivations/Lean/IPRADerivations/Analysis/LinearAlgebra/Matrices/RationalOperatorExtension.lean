import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompressionEnergy
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInducedMetric
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOperatorEnergy

/-! # Extending an operator from coordinates to the ambient space

For full-column-rank F, project onto its image and read coordinates there.
The resulting map R satisfies RF = I and costs at most one in the induced
metric. Thus GTR extends the prescribed action Fx ↦ GTx for every
column x and preserves the given squared gain bound. G may be singular. -/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalOperatorExtension

open_ipra
open RationalArgmin (rationalLE)
open RationalGaussianEmbedding (scalarZero)
open RationalGramPullback (metricGram_right_factor metricGram_congr_matEq)
open RationalIdentityMetric (sym pivots)
open RationalIndependentColumns (induced_left_inverse induced_projector)
open RationalLiftCompression (projector_loewner)
open RationalLocalInversion (scaleMat)
open RationalLoewnerAndFischer (loewnerLe_congr_matEq loewnerLe_scaleMat loewnerLe_trans)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricTraceInequalities (rectMetricAdjoint metricGram_mul_le)
open RationalPositiveDefiniteEquivalence (loewnerLe)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G H K T a b r k q : PTm n}

def reader (H F b k : PTm n) : PTm n :=
  rectMetricAdjoint H (metricGram H F b k) F b k

def extend (H F G T b k a r : PTm n) : PTm n :=
  matMul (matMul G T a r k) (reader H F b k) a k b

ipra_subst reader
ipra_subst extend

theorem reader_map (hn : Γ ⊢[PRAAx] nonzero (determinant (metricGram H F b k) k)) :
    Γ ⊢[PRAAx] matEq (matMul (reader H F b k) F k b k) (identityMat k) k k :=
  induced_left_inverse _ _ _ _ _ hn (matEq_refl _ _ _)

theorem reader_energy (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hn : Γ ⊢[PRAAx] nonzero (determinant (metricGram H F b k) k)) :
    Γ ⊢[PRAAx] loewnerLe (metricGram (metricGram H F b k) (reader H F b k) k b) H b := by
  refine loewnerLe_congr_matEq ?_ (matEq_refl _ _ _) (projector_loewner sh ph hn)
  exact matEq_trans (metricGram_congr_matEq (matEq_refl _ _ _)
    (matEq_symm (induced_projector H F b k))) (metricGram_right_factor _ _ _ _ _ _)

theorem extend_map (G T a r : PTm n)
    (hn : Γ ⊢[PRAAx] nonzero (determinant (metricGram H F b k) k)) :
    Γ ⊢[PRAAx] matEq (matMul (extend H F G T b k a r) F a b k) (matMul G T a r k) a k := by
  unfold extend
  ipra_mat_mul [reader_map hn]

/-- Any contractive coordinate reader suffices, including a realification. -/
theorem compose_energy {R S : PTm n} (hq : Γ ⊢[PRAAx] rationalLE scalarZero q)
    (hr : Γ ⊢[PRAAx] loewnerLe (metricGram S R k b) H b)
    (ht : Γ ⊢[PRAAx] loewnerLe (metricGram (metricGram K G a r) T r k) (scaleMat q S k k) k) :
    Γ ⊢[PRAAx] loewnerLe (metricGram K (matMul (matMul G T a r k) R a k b) a b)
      (scaleMat q H b b) b := by
  have hc := loewnerLe_congr_matEq (matEq_symm (metricGram_right_factor K G T a r k))
    (matEq_refl _ _ _) ht
  exact loewnerLe_trans (metricGram_mul_le R b hc) (loewnerLe_scaleMat q _ _ b hq hr)

theorem extend_energy (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (hn : Γ ⊢[PRAAx] nonzero (determinant (metricGram H F b k) k))
    (hq : Γ ⊢[PRAAx] rationalLE scalarZero q)
    (ht : Γ ⊢[PRAAx] loewnerLe (metricGram (metricGram K G a r) T r k)
      (scaleMat q (metricGram H F b k) k k) k) :
    Γ ⊢[PRAAx] loewnerLe (metricGram K (extend H F G T b k a r) a b) (scaleMat q H b b) b :=
  compose_energy hq (reader_energy sh ph hn) ht

theorem euclidean_extension
    (hn : Γ ⊢[PRAAx] nonzero (determinant (metricGram (identityMat b) F b k) k))
    (hq : Γ ⊢[PRAAx] rationalLE scalarZero q)
    (ht : Γ ⊢[PRAAx] loewnerLe (metricGram (metricGram (identityMat a) G a r) T r k)
      (scaleMat q (metricGram (identityMat b) F b k) k k) k) :
    let A := extend (identityMat b) F G T b k a r
    Γ ⊢[PRAAx] matEq (matMul A F a b k) (matMul G T a r k) a k ⋏
      loewnerLe (metricGram (identityMat a) A a b) (scaleMat q (identityMat b) b b) b :=
  .andI (extend_map G T a r hn) (extend_energy (sym b) (pivots b) hn hq ht)

#print axioms subst_reader
#print axioms subst_extend
#print axioms reader_map
#print axioms reader_energy
#print axioms extend_map
#print axioms compose_energy
#print axioms extend_energy
#print axioms euclidean_extension

end LeanProofs.IPRA.Analysis.RationalOperatorExtension
