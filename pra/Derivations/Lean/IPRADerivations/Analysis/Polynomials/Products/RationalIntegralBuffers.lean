import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPrimeIntegral

/-! # Prime-integral rational coefficient buffers

Read, pad, scale and convolve using the same integrality predicate as
polynomial powers. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralBuffers

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_normalize)
open RationalIntegerNormalization (normalize)
open RationalPolynomialBuffersGaussianEmbedding (padded scaled scaled_lookup)
open RationalPolynomialProductGaussianEmbedding (contribution product product_lookup)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
open private contribution_integral from IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPrimeIntegral

export RationalPolynomialPrimeIntegral (coefficients subst_coefficients)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem transfer (p : PTm n) {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b)
    (h : Γ ⊢[PRAAx] integral p b) : Γ ⊢[PRAAx] integral p a :=
  integral_congr p e h

theorem integer (p : PTm n) (u : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (normalize u one) :=
  integral_normalize p one u hp (le_refl _) (ValuationMul.not_dvd_one hp.andE₁)

theorem get (p C H i : PTm n) (h : Γ ⊢[PRAAx] coefficients p C H) (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] integral p (entry C i) :=
  RationalPolynomialPrimeIntegral.read p C H i h hi

theorem pad (p C H i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] coefficients p C H) : Γ ⊢[PRAAx] integral p (padded C H i) :=
  RationalPolynomialPrimeIntegral.padded_integral p C H i hp h

theorem scale (p C x i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integral p x)
    (hc : Γ ⊢[PRAAx] integral p (entry C i)) (hi : Γ ⊢[PRAAx] lt i (length C)) :
    Γ ⊢[PRAAx] integral p (entry (scaled C x) i) :=
  transfer _ (scaled_lookup C x i hi) (integral_multiply _ _ _ hp hx hc)

theorem part (p P Q N M k i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] coefficients p P (succ N)) (right : Γ ⊢[PRAAx] coefficients p Q (succ M))
    (hi : Γ ⊢[PRAAx] lt i (succ N)) : Γ ⊢[PRAAx] integral p (contribution P Q M k i) :=
  contribution_integral p P Q M k i hp (get _ _ _ _ left hi) right

theorem convolution (p P Q N M k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] coefficients p P (succ N)) (right : Γ ⊢[PRAAx] coefficients p Q (succ M))
    (hk : Γ ⊢[PRAAx] le k (N+M)) :
    Γ ⊢[PRAAx] integral p (entry (product P Q N M) k) :=
  transfer _ (product_lookup _ _ _ _ _ hk)
    (RationalPolynomialPrimeIntegral.convolution_integral _ _ _ _ _ _ hp left right)

#print axioms convolution

end LeanProofs.IPRA.Analysis.RationalIntegralBuffers
