import IPRADerivations.Analysis.Polynomials.Products.RationalWeightedConvolution
import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalConstantMatrix

/-! # Local integrality of constant polynomials and weighted products -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralBuffers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry entry_congr)
open RationalConstantMatrix (buffer subst_buffer buffer_before buffer_last)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalPolynomialPrimeIntegral (zero_integral)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a d i : PTm n}

theorem constant_at (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integral p a)
    (hi : Γ ⊢[PRAAx] lt i (succ d)) : Γ ⊢[PRAAx] integral p (entry (buffer a d) i) := by
  ipra_cases (lt_or_le i d) as [before,last] with [hp,ha,hi]
  · exact transfer _ (buffer_before _ _ _ before) (zero_integral _ hp)
  · have e := le_antisymm (Common.le_of_lt_succ hi) last
    exact transfer _ ((entry_congr (.eqRefl _) e).eqTrans (buffer_last _ _)) ha

theorem constant (d : PTm n) (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] integral p a) :
    Γ ⊢[PRAAx] coefficients p (buffer a d) (succ d) := by
  unfold coefficients
  ipra_enter [hi] with [hp,ha] using [subst_prime,subst_integral,subst_buffer]
  exact constant_at hp ha hi

#print axioms constant

end LeanProofs.IPRA.Analysis.RationalIntegralBuffers

namespace LeanProofs.IPRA.Analysis.RationalWeightedConvolution

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open RationalConstantMatrix (buffer)
open RationalGaussianEmbedding (scalarOne subst_scalarOne)
open RationalPolynomialProductGaussianEmbedding (product subst_product)
open RationalWeightedLocal (coefficients subst_coefficients ordinary strip)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm n}

/-- Multiplying by an integral polynomial preserves a single local weight. -/
theorem weighted_product {a b C D : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] coefficients p q C (succ a))
    (hd : Γ ⊢[PRAAx] RationalIntegralBuffers.coefficients p D (succ b)) :
    Γ ⊢[PRAAx] coefficients p q (product C D a b) (succ (a+b)) := by
  have right : Γ ⊢[PRAAx] coefficients p scalarOne D (succ b) := by
    unfold coefficients
    ipra_enter [hi] with [hp,hd] using [Fermat.subst_prime,subst_scalarOne,
      RationalIntegralBuffers.subst_coefficients]
    exact ordinary _ _ hp (RationalIntegralBuffers.get _ _ _ _ hd hi)
  unfold coefficients
  ipra_enter [hi] with [hp,hc,right] using [Fermat.subst_prime,subst_coefficients,subst_product,
    subst_scalarOne]
  exact strip _ _ _ (convolution _ _ _ _ _ _ _ _ hp hc right (Common.le_of_lt_succ hi))

/-- Widen a polynomial by multiplying it by a padded one. -/
theorem weighted_pad (b : PTm n) {a C : PTm n} (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] coefficients p q C (succ a)) :
    Γ ⊢[PRAAx] coefficients p q (product C (buffer scalarOne b) a b) (succ (a+b)) :=
  weighted_product hp hc (RationalIntegralBuffers.constant b hp (RationalIntegralBuffers.integer _ _ hp))

#print axioms weighted_pad

end LeanProofs.IPRA.Analysis.RationalWeightedConvolution
