import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTwistedPairing

/-! # Pairing the weighted evaluations in the dual metric

Before applying the inverse metric, the weighted evaluations
carry the same pairing with the dual metric. Their dimension
depends only on the number of input coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalRowProducts

open_ipra

open RationalDivision (rationalEq_refl)
open RationalGramPullback (metricGram_pullback)
open RationalLiftChainExchange (metricGram_scale_metric)
open RationalLiftCompression (energy_pairing pairing)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right ratInv_symmetric
  symmetric_to_matEq_transpose)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {h E F : PTm 2} {G H V s m k d x L : PTm n}

def evaluations (h w F : PTm 2) (s d k x L : PTm n) :=
  matMul (combine h w F s d x) L s d k

theorem inverse_gram (hs : Γ ⊢[PRAAx] symmetric H s)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s)) :
    Γ ⊢[PRAAx] matEq (metricGram H (ratInv H s) s s) (ratInv H s) s s := by
  unfold metricGram
  ipra_mat_mul [ratInv_mul_right H s hn,
    symmetric_to_matEq_transpose (ratInv_symmetric H s hs hn)]

theorem evaluation_gram (c : PTm n) (w : PTm 2)
    (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (e : Γ ⊢[PRAAx] factors h E F s m x (matMul G V m m k) k d L) :
    let U := assembly c G H h w E s m x
    let D := scaleMat c (ratInv H s) s s
    let Z := evaluations h w F s d k x L
    Γ ⊢[PRAAx] matEq (metricGram D Z s k) (pairing G V U m k) k k := by
  intro U D Z
  have pull := metricGram_pullback (adjoint_factor H w e) (inverse_gram hs hn)
  exact ipra_chain matEq_trans with matEq_symm [metricGram_scale_metric c (ratInv H s) Z s k,
    ← scaleMat_congr_matEq (rationalEq_refl c) pull,
    ← energy_pairing c (synthesis h w E s m x) V k gs hs hn]

#print axioms inverse_gram
#print axioms evaluation_gram

end LeanProofs.IPRA.Analysis.RationalRowProducts
