import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalComplexSimilarity
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEnergyPairing

/-! # Recovering a similarity from normalized images

Given Q W' = P W, use Q⁻¹ P to compare the unnormalized families.
The two pullback laws determine its multiplier, and the second one
already ensures that Q has an inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLiftCompression

open_ipra

open RationalDivision (divide reciprocal rationalEq_trans)
open RationalGramPullback (metricGram_pullback metricGram_nonzero_factors)
open RationalLiftChainExchange (metricGram_scale_metric)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_comm scaleMat_scaleMat matEq_scaleMat_reciprocal
  determinant_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right)
open RationalPrimeValuation (nonzero nonzero_power nonzero_multiply)
open RationalPrimeValuationOrder (nonzero_of_rationalEq nonzero_divide)
open RationalProjectedEnergy (energy)
open RationalRealification (realify scalarAction scalarNormSq scalar_similarity)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSymmetricFactorization (symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {H K H' W W' s t k d d' P Q : PTm n}

def comparisonMap (P Q t s : PTm n) := matMul (ratInv Q t) P t t s

ipra_subst comparisonMap [subst_matMul,subst_ratInv]

theorem normalized_similarity (hn : Γ ⊢[PRAAx] nonzero (determinant H' t))
    (hd : Γ ⊢[PRAAx] nonzero d')
    (hp : Γ ⊢[PRAAx] matEq (metricGram K P t s) (scaleMat d H s s) s s)
    (hq : Γ ⊢[PRAAx] matEq (metricGram K Q t t) (scaleMat d' H' t t) t t)
    (same : Γ ⊢[PRAAx] matEq (matMul Q W' t t k) (matMul P W t s k) t k) :
    let A := comparisonMap P Q t s
    Γ ⊢[PRAAx] matEq W' (matMul A W t s k) t k ⋏
      matEq (metricGram H' A t s) (scaleMat (divide d d') H s s) s s := by
  intro A
  have nz := nonzero_of_rationalEq (nonzero_multiply (nonzero_power t hd) hn)
    (rationalEq_trans (determinant_congr_matEq _ _ t hq) (determinant_scaleMat d' H' t))
  have nq := (metricGram_nonzero_factors nz).andE₂
  have act : Γ ⊢[PRAAx] matEq W' (matMul A W t s k) t k :=
    ipra_chain matEq_trans [matEq_symm (matMul_inverse_pair_left W' k (ratInv_mul_left Q t nq)),
      matMul_congr_right (ratInv Q t) t t k same,matEq_symm (matMul_assoc (ratInv Q t) P W t t s k)]
  have qa := matMul_inverse_pair_left P s (ratInv_mul_right Q t nq)
  have eq := metricGram_pullback (matEq_symm qa) hq
  have sc := matEq_trans (matEq_symm (metricGram_scale_metric d' H' A t s))
    (matEq_trans (matEq_symm eq) hp)
  exact .andI act (ipra_chain matEq_trans [matEq_scaleMat_reciprocal hd sc,
    scaleMat_comm (reciprocal d') d H s s,scaleMat_scaleMat d (reciprocal d') H s s])

variable {G G' B B' V V' m b : PTm n}

theorem energy_pairing_of_normalizations (w : PTm n)
    (gs : Γ ⊢[PRAAx] symmetric G m) (hs : Γ ⊢[PRAAx] symmetric H s)
    (hn : Γ ⊢[PRAAx] nonzero (determinant H s))
    (gs' : Γ ⊢[PRAAx] symmetric G' b) (hs' : Γ ⊢[PRAAx] symmetric H' t)
    (hn' : Γ ⊢[PRAAx] nonzero (determinant H' t))
    (hd : Γ ⊢[PRAAx] nonzero d) (hd' : Γ ⊢[PRAAx] nonzero d')
    (hp : Γ ⊢[PRAAx] matEq (metricGram K P t s) (scaleMat d H s s) s s)
    (hq : Γ ⊢[PRAAx] matEq (metricGram K Q t t) (scaleMat d' H' t t) t t)
    (same : Γ ⊢[PRAAx] matEq (matMul Q (adjointImage G' H' B' V' b t k) t t k)
      (matMul P (adjointImage G H B V m s k) t s k) t k) :
    let U := scaleMat w (energy G H B m s) m m
    let U' := scaleMat w (energy G' H' B' b t) b b
    let ρ := divide d d'
    Γ ⊢[PRAAx] nonzero ρ ⋏
      matEq (pairing G' V' U' b k) (scaleMat ρ (pairing G V U m k) k k) k k := by
  intro U U' ρ
  have cmp := normalized_similarity hn' hd' hp hq same
  exact .andI (nonzero_divide hd hd')
    (energy_pairing_transport w gs hs hn gs' hs' hn' cmp.andE₁ cmp.andE₂)

theorem energy_pairing_of_twists (w X Y r a c a' c' : PTm n) :
    let s := r*two
    let H := realify X Y r r
    let U := scaleMat w (energy G H B m s) m m
    let U' := scaleMat w (energy G' H B' b s) b b
    let ρ := divide (scalarNormSq a c) (scalarNormSq a' c')
    (Γ ⊢[PRAAx] symmetric G m) → (Γ ⊢[PRAAx] symmetric G' b) →
    (Γ ⊢[PRAAx] symmetric H s) → (Γ ⊢[PRAAx] nonzero (determinant H s)) →
    (Γ ⊢[PRAAx] nonzero (scalarNormSq a c)) → (Γ ⊢[PRAAx] nonzero (scalarNormSq a' c')) →
    (Γ ⊢[PRAAx] matEq (matMul (scalarAction a' c' r) (adjointImage G' H B' V' b s k) s s k)
      (matMul (scalarAction a c r) (adjointImage G H B V m s k) s s k) s k) →
    (Γ ⊢[PRAAx] nonzero ρ ⋏
      matEq (pairing G' V' U' b k) (scaleMat ρ (pairing G V U m k) k k) k k) := by
  intro s H U U' ρ gs gs' hs hn hd hd' same
  exact energy_pairing_of_normalizations w gs hs hn gs' hs hn hd hd'
    (scalar_similarity a c X Y r) (scalar_similarity a' c' X Y r) same

#print axioms normalized_similarity
#print axioms energy_pairing_of_normalizations
#print axioms energy_pairing_of_twists

end LeanProofs.IPRA.Analysis.RationalLiftCompression
