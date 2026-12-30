import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyOverlap
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftPairingRank
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalLiftChainExchange

/-! # Comparing lifts by the images under adjoint maps

Take U = c B B* and form the pairing Vᵀ G U V. It is enough to
compare the smaller column families B* V up to a similarity. The
ambient spaces of the two lifts can have different dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra

open RationalDivision (rationalEq_refl rationalEq_trans)
open RationalFullRankSolver (fullColumns gram_of_rank)
open RationalGramPullback (metricGram_pullback)
open RationalLiftChainExchange (metricGram_scale_metric)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq scaleMat_comm determinant_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricTraceInequalities (rectMetricAdjoint rectMetricAdjoint_pair adjoint_pair_flip)
open RationalPrimeValuation (nonzero nonzero_multiply nonzero_power)
open RationalPrimeValuationOrder (nonzero_of_rationalEq)
open RationalProjectedEnergy (energy)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric positivePivots symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {G H B V m s k c : PTm n}

def adjointImage (G H B V m s k : PTm n) :=
  matMul (rectMetricAdjoint G H B m s) V s m k

theorem energy_pairing (c B V k : PTm n) (gs : Γ ⊢[PRAAx] symmetric G m)
    (hs : Γ ⊢[PRAAx] symmetric H s) (hn : Γ ⊢[PRAAx] nonzero (determinant H s)) :
    Γ ⊢[PRAAx] matEq (pairing G V (scaleMat c (energy G H B m s) m m) m k)
      (scaleMat c (metricGram H (adjointImage G H B V m s k) s k) k k) k k := by
  have adj := adjoint_pair_flip gs hs (rectMetricAdjoint_pair G H B m s hn)
  unfold pairing RationalMetricPairing.pairing energy metricGram adjointImage
  ipra_mat_expr [adj]

theorem energy_pairing_nonzero
    (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hp : Γ ⊢[PRAAx] positivePivots H s) (hc : Γ ⊢[PRAAx] nonzero c)
    (rank : Γ ⊢[PRAAx] fullColumns (adjointImage G H B V m s k) s k) :
    Γ ⊢[PRAAx] nonzero (determinant (pairing G V (scaleMat c (energy G H B m s) m m) m k) k) := by
  have eq := energy_pairing c B V k gs hs (symmetric_positive_nonzero H s hs hp)
  have good := symmetric_positive_nonzero _ k
    (RationalMatrixTraceAndProjectors.metricGram_symmetric _ _ _ _ hs)
    (gram_of_rank _ _ _ _ hs hp rank)
  exact nonzero_of_rationalEq (nonzero_multiply (nonzero_power k hc) good)
    (rationalEq_trans (determinant_congr_matEq _ _ k eq) (determinant_scaleMat _ _ k))

theorem energy_pairing_transport {G' H' B' V' b t A ρ : PTm n} (c : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (gs' : Γ ⊢[PRAAx] symmetric G' b) (hs' : Γ ⊢[PRAAx] symmetric H' t)
    (hn' : Γ ⊢[PRAAx] nonzero (determinant H' t))
    (act : Γ ⊢[PRAAx] matEq (adjointImage G' H' B' V' b t k)
      (matMul A (adjointImage G H B V m s k) t s k) t k)
    (sim : Γ ⊢[PRAAx] matEq (metricGram H' A t s) (scaleMat ρ H s s) s s) :
    let U := scaleMat c (energy G H B m s) m m
    let U' := scaleMat c (energy G' H' B' b t) b b
    Γ ⊢[PRAAx] matEq (pairing G' V' U' b k) (scaleMat ρ (pairing G V U m k) k k) k k := by
  intro U U'
  let W := adjointImage G H B V m s k
  have pull := matEq_trans (metricGram_pullback act sim) (metricGram_scale_metric ρ H W s k)
  exact ipra_chain matEq_trans [energy_pairing c B' V' k gs' hs' hn',
    scaleMat_congr_matEq (rationalEq_refl c) pull,scaleMat_comm c ρ (metricGram H W s k) k k,
    scaleMat_congr_matEq (rationalEq_refl ρ) (matEq_symm (energy_pairing c B V k gs hs hn))]

#print axioms energy_pairing
#print axioms energy_pairing_nonzero
#print axioms energy_pairing_transport

end LeanProofs.IPRA.Analysis.RationalLiftCompression
