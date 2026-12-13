import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalJetExponentialScalar
import IPRADerivations.Analysis.Polynomials.Products.Powers.RationalPolynomialPowers

/-! Prime-integral coefficient lists are closed under the original
rational polynomial convolution. Both truncation branches contribute
the normalized rational zero, including outside the declared support. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 6800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalPolynomialProduct (subst_data)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_normalize integral_multiply integral_sum)
open RationalGaussianEmbedding (scalarZero)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside subst_padded)
open RationalPolynomialProductGaussianEmbedding
  (coefficient contribution contribution_body_at contribution_inside contribution_outside
   product product_lookup subst_coefficient subst_product)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficients (p A N : PTm n) := Fm.all (lt (var 0) (Syn.shift N) ⟶
  integral (Syn.shift p) (entry (Syn.shift A) (var 0)))
ipra_subst coefficients [Syn.subst_shift,Syn.shift_subst]

theorem read (p A N i : PTm n)
    (h : Γ ⊢[PRAAx] coefficients p A N) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] integral p (entry A i) := by
  ipra_elim h at i with [hi] using [coefficients,subst_integral,subst_entry]

theorem zero_integral (p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p scalarZero :=
  integral_normalize p one (ZT.ofNat zero) hp (le_refl one) (ValuationMul.not_dvd_one hp.andE₁)

theorem padded_integral (p A N i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] coefficients p A N) :
    Γ ⊢[PRAAx] integral p (padded A N i) := by
  ipra_cases (lt_or_le i N) as [early,late] with [hp,h]
  · exact integral_congr p (padded_inside A N i early) (read _ _ _ _ h early)
  · exact integral_congr p (padded_outside A N i late) (zero_integral _ hp)

private theorem contribution_integral (p A B M k i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] integral p (entry A i))
    (hb : Γ ⊢[PRAAx] coefficients p B (succ M)) :
    Γ ⊢[PRAAx] integral p (contribution A B M k i) := by
  ipra_cases (lt_or_le k i) as [late,early] with [hp,ha,hb]
  · exact integral_congr p (contribution_outside A B M k i late) (zero_integral _ hp)
  · exact integral_congr p (contribution_inside A B M k i early)
      (integral_multiply _ _ _ hp ha (padded_integral _ _ _ _ hp hb))

theorem convolution_integral (p A B t M k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A t)
    (hb : Γ ⊢[PRAAx] coefficients p B (succ M)) :
    Γ ⊢[PRAAx] integral p (coefficient A B M t k) := by
  unfold coefficient
  refine integral_sum _ _ _ _ hp ?_
  unfold RationalDeterminantPrimeIntegral.integralTerms
  ipra_enter [hi] with [hp,ha,hb] using [Fermat.subst_prime,subst_coefficients,subst_data]
  exact integral_congr _ (contribution_body_at _ _ _ _ _)
    (contribution_integral _ _ _ _ _ _ hp (read _ _ _ _ ha hi) hb)

theorem integral_product (p A B N M : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N))
    (hb : Γ ⊢[PRAAx] coefficients p B (succ M)) :
    Γ ⊢[PRAAx] coefficients p (product A B N M) (succ (N+M)) := by
  unfold coefficients
  ipra_enter [hi] with [hp,ha,hb] using [Fermat.subst_prime,subst_coefficients,subst_product]
  exact integral_congr _ (product_lookup _ _ _ _ _ (Common.le_of_lt_succ hi))
    (convolution_integral _ _ _ _ _ _ hp ha hb)

#print axioms padded_integral
#print axioms convolution_integral
#print axioms integral_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalJetExponential
