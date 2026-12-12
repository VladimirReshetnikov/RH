import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalLattice
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.SpecializeTactic

/-! Integrality at a prime passes through the rational polynomial
buffers, including zero padding and the exact convolution program. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalCoefficient

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalPolynomialProduct (data subst_data)
open Primes (prime)
open RationalArithmetic (add multiply)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_add integral_multiply integral_sum integralTerms)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalIntegerNormalization (normalize normalize_unit_denominator)
open RationalPolynomialBuffersGaussianEmbedding
  (padded padded_inside padded_outside scaled scaled_lookup leftPad pad_lookup
   pad_coefficient_after pad_coefficient_before)
open RationalPolynomialProductGaussianEmbedding
  (contribution contribution_inside contribution_outside contribution_body_at contributionBody product product_lookup)
open RationalSupMetric (denominatorOf)
open ValuationMul (not_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def coefficients (p C H : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift H) ⟶ integral (Syn.shift p) (entry (Syn.shift C) (var 0)))

ipra_subst coefficients [subst_integral,subst_lt,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem transfer (p : PTm n) {a b : PTm n} (e : Γ ⊢[PRAAx] a ≐ b)
    (h : Γ ⊢[PRAAx] integral p b) : Γ ⊢[PRAAx] integral p a := by
  ipra_rw [e] using [subst_integral]
  exact h

theorem integer (p : PTm n) (u : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (normalize u one) :=
  .impI ((not_dvd_one hp.andE₁).wk.impE (dvd_congr (normalize_unit_denominator u) Prf.hyp0))

theorem get (p C H i : PTm n) (h : Γ ⊢[PRAAx] coefficients p C H) (hi : Γ ⊢[PRAAx] lt i H) :
    Γ ⊢[PRAAx] integral p (entry C i) := by
  ipra_specialize h at i as v with [hi] using [coefficients,subst_integral,subst_entry]
  exact v

theorem pad (p C H i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] coefficients p C H) : Γ ⊢[PRAAx] integral p (padded C H i) := by
  ipra_cases (lt_or_le i H) as [hi,ho] with [hp,h]
  · exact transfer _ (padded_inside C H i hi) (get _ _ _ _ h hi)
  · exact transfer _ (padded_outside C H i ho) (integer _ _ hp)

theorem scale (p C x i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integral p x)
    (hc : Γ ⊢[PRAAx] integral p (entry C i)) (hi : Γ ⊢[PRAAx] lt i (length C)) :
    Γ ⊢[PRAAx] integral p (entry (scaled C x) i) :=
  transfer _ (scaled_lookup C x i hi) (integral_multiply _ _ _ hp hx hc)

theorem part (p P Q N M k i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] coefficients p P (succ N)) (right : Γ ⊢[PRAAx] coefficients p Q (succ M))
    (hi : Γ ⊢[PRAAx] lt i (succ N)) : Γ ⊢[PRAAx] integral p (contribution P Q M k i) := by
  ipra_cases (lt_or_le k i) as [outside,inside] with [hp,left,right,hi]
  · exact transfer _ (contribution_outside _ _ _ _ _ outside) (integer _ _ hp)
  · exact transfer _ (contribution_inside _ _ _ _ _ inside)
      (integral_multiply _ _ _ hp (get _ _ _ _ left hi) (pad _ _ _ _ hp right))

theorem convolution (p P Q N M k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (left : Γ ⊢[PRAAx] coefficients p P (succ N)) (right : Γ ⊢[PRAAx] coefficients p Q (succ M))
    (hk : Γ ⊢[PRAAx] le k (N+M)) :
    Γ ⊢[PRAAx] integral p (entry (product P Q N M) k) := by
  refine transfer _ (product_lookup _ _ _ _ _ hk)
    (integral_sum contributionBody p (data P Q M k) (succ N) hp ?_)
  unfold integralTerms
  ipra_enter [hi] with [hp,left,right] using [Fermat.subst_prime,subst_coefficients,subst_data]
  ipra_scope i sh Δ shifting [P,Q,M,k]
  exact transfer _ (contribution_body_at P' Q' M' k' i) (part _ _ _ _ _ _ _ hp left right hi)

#print axioms convolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalCoefficient
