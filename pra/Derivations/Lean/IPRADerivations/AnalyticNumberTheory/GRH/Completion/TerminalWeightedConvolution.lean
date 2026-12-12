import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedLocal
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalGaussianRealPart

/-! A constant multiplier passes through the entire finite sum.
In a convolution, the two input multipliers combine multiplicatively. -/

set_option autoImplicit false
set_option maxHeartbeats 490000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedConvolution

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr length)
open GaussianRationalPolynomialProduct (data subst_data)
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open RationalPolynomialBuffersGaussianEmbedding (padded padded_inside padded_outside scaled scaled_lookup)
open RationalPolynomialProductGaussianEmbedding
  (contribution contribution_inside contribution_outside contribution_body_at contributionBody product product_lookup)
open TerminalWeightedLocal (weighted subst_weighted coefficients subst_coefficients congr get empty)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def terms (body : PTm 2) (p c N x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift N) ⟶ weighted (Syn.shift p) (Syn.shift c) (inst2 body (var 0) (Syn.shift x)))

ipra_subst terms [subst_weighted,subst_lt,subst_inst2,Syn.subst_shift,Syn.shift_subst]

theorem fold (body : PTm 2) (p c N x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] terms body p c N x) :
    Γ ⊢[PRAAx] weighted p c (RationalFiniteSum.sum body N x) := by
  ipra_induct_upto N (by exact ⟨trivial,trivial⟩) using [subst_weighted,RationalFiniteSum.subst_sum]
  · exact congr _ (.eqRefl _) (RationalGaussianRealPart.rational_sum_zero _ _) (empty _ _ hp)
  · ipra_step [ih,hi] with [hp,h] using
      [subst_weighted,RationalFiniteSum.subst_sum,Fermat.subst_prime,subst_terms]
    ipra_specialize h at (var 0) as part with [hi] using [terms,subst_weighted,subst_inst2]
    exact congr _ (.eqRefl _) (RationalFiniteSum.sum_succ _ _ _) (TerminalWeightedLocal.sum _ _ _ _ hp ih part)

theorem single (p c C : PTm n) (h : Γ ⊢[PRAAx] weighted p c (entry C zero)) :
    Γ ⊢[PRAAx] coefficients p c C one := by
  unfold coefficients
  ipra_enter [hi] with [h] using [subst_weighted,subst_entry]
  exact congr _ (.eqRefl _) (entry_congr (.eqRefl _) (le_antisymm (Common.le_of_lt_succ hi) (zero_le _))) h

theorem pad (p c C H i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] coefficients p c C H) : Γ ⊢[PRAAx] weighted p c (padded C H i) := by
  ipra_cases (lt_or_le i H) as [hi,ho] with [hp,h]
  · exact congr _ (.eqRefl _) (padded_inside C H i hi) (get _ _ _ _ _ h hi)
  · exact congr _ (.eqRefl _) (padded_outside C H i ho) (empty _ _ hp)

theorem scale (p c C x i : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integral p x)
    (hc : Γ ⊢[PRAAx] weighted p c (entry C i)) (hi : Γ ⊢[PRAAx] lt i (length C)) :
    Γ ⊢[PRAAx] weighted p c (entry (scaled C x) i) :=
  congr _ (.eqRefl _) (scaled_lookup C x i hi) (TerminalWeightedLocal.left _ _ _ _ hp hx hc)

theorem part (p a b P Q N M k i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hP : Γ ⊢[PRAAx] coefficients p a P (succ N)) (hQ : Γ ⊢[PRAAx] coefficients p b Q (succ M))
    (hi : Γ ⊢[PRAAx] lt i (succ N)) :
    Γ ⊢[PRAAx] weighted p (multiply a b) (contribution P Q M k i) := by
  ipra_cases (lt_or_le k i) as [outside,inside] with [hp,hP,hQ,hi]
  · exact congr _ (.eqRefl _) (contribution_outside _ _ _ _ _ outside) (empty _ _ hp)
  · exact congr _ (.eqRefl _) (contribution_inside _ _ _ _ _ inside)
      (TerminalWeightedLocal.product _ _ _ _ _ hp (get _ _ _ _ _ hP hi) (pad _ _ _ _ _ hp hQ))

theorem convolution (p a b P Q N M k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hP : Γ ⊢[PRAAx] coefficients p a P (succ N)) (hQ : Γ ⊢[PRAAx] coefficients p b Q (succ M))
    (hk : Γ ⊢[PRAAx] le k (N+M)) :
    Γ ⊢[PRAAx] weighted p (multiply a b) (entry (product P Q N M) k) := by
  refine congr _ (.eqRefl _) (product_lookup _ _ _ _ _ hk)
    (fold contributionBody p _ (succ N) (data P Q M k) hp ?_)
  unfold terms
  ipra_enter [hi] with [hp,hP,hQ] using [Fermat.subst_prime,subst_coefficients,subst_data]
  ipra_scope i sh Δ shifting [P,Q,M,k]
  exact congr _ (.eqRefl _) (contribution_body_at P' Q' M' k' i) (part _ _ _ _ _ _ _ _ _ hp hP hQ hi)

#print axioms convolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalWeightedConvolution
