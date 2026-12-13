import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalWeightedConvolution

/-! Homogeneous prices multiply because the two exponents add to the same value throughout a convolution diagonal. No unit hypothesis is needed in this direction. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (scalarZero scalarOne)
open RationalPrimeValuation (value nonzero value_multiply value_ratio subst_nonzero subst_value)
open TerminalIndexedCharge (weight subst_weight)
open TerminalIndexedValuation (pays subst_pays)
open TerminalLatticeChart (pick pick_ok pick_min tilt subst_tilt strict_tilt)
open TerminalNewtonPrefix (subst_zle)
open PolynomialBisection (zle_congr)
open TerminalLocalIndex (discrete)
open Primes (prime)
open TerminalLatticeChart (higher barrier barrier_iff subst_barrier)
open TerminalIndexedFactors (factors)
open Fermat (subst_prime)
open RationalPolynomialProductGaussianEmbedding (contribution contribution_inside contribution_outside
  coefficient product contributionBody contribution_body_at product_lookup subst_product)
open RationalPolynomialBuffersGaussianEmbedding (padded_inside padded_outside)
open GaussianRationalPolynomialProduct (data subst_data)
open TerminalLatticeChart (exceptAt isolate)
open TerminalWeightedConvolution (terms fold)
open RationalPrimeValuation (ratio)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (p a b : PTm n)

theorem entry_paid (P N i : PTm n) (h : Γ ⊢[PRAAx] allPaid p a b P N)
    (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] pays p (entry P i) a b i := by
  ipra_elim h at i with [hi] using [allPaid,subst_pays]

theorem weight_add (k i j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] k ≐ i+j) :
    Γ ⊢[PRAAx] weight p a b k ≐ multiply (weight p a b i) (weight p a b j) := by
  unfold weight
  refine Prf.eqTrans ?_ (TerminalIndexedRatio.add _ _ _ _ _ hp).eqSymm
  ipra_rw [e,add_mul,add_mul]

variable (P Q N M : PTm n)

theorem part_paid (k i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] allPaid p a b P N) (g : Γ ⊢[PRAAx] allPaid p a b Q M)
    (hi : Γ ⊢[PRAAx] le i N) :
    Γ ⊢[PRAAx] TerminalWeightedLocal.weighted p (weight p a b k) (contribution P Q M k i) := by
  ipra_cases (lt_or_le k i) as [big,small] with [hp,f,g,hi]
  · exact TerminalWeightedLocal.congr _ (.eqRefl _) (contribution_outside _ _ _ _ _ big)
      (TerminalWeightedLocal.empty _ _ hp)
  have x := (TerminalIndexedValuation.scaled p _ a b i hp).iffMp (entry_paid _ _ _ _ _ _ f hi)
  let j := monus k i
  refine TerminalWeightedLocal.congr _ (weight_add p a b k i j hp (eq_add_of_le small))
    (contribution_inside _ _ _ _ _ small) (TerminalWeightedLocal.product _ _ _ _ _ hp x ?_)
  ipra_cases (lt_or_le M j) as [far,ok] with [hp,g]
  · exact TerminalWeightedLocal.congr _ (.eqRefl _) (padded_outside _ _ _ far)
      (TerminalWeightedLocal.empty _ _ hp)
  · exact TerminalWeightedLocal.congr _ (.eqRefl _) (padded_inside _ _ _ ((succ_monus_succ _ _).eqTrans ok))
      ((TerminalIndexedValuation.scaled p _ a b j hp).iffMp (entry_paid _ _ _ _ _ _ g ok))

theorem product_paid (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] allPaid p a b P N) (g : Γ ⊢[PRAAx] allPaid p a b Q M)
    (hk : Γ ⊢[PRAAx] le k (N+M)) :
    Γ ⊢[PRAAx] pays p (entry (product P Q N M) k) a b k := by
  refine (TerminalIndexedValuation.scaled _ _ _ _ _ hp).iffMpr ?_
  refine TerminalWeightedLocal.congr _ (.eqRefl _) (product_lookup _ _ _ _ _ hk)
    (fold contributionBody p _ (succ N) (data P Q M k) hp ?_)
  unfold terms
  ipra_enter [hi] with [hp,f,g] using [subst_prime,subst_allPaid,subst_data]
  ipra_scope i sh Δ shifting [P,Q,M,k]
  exact TerminalWeightedLocal.congr _ (.eqRefl _) (contribution_body_at P' Q' M' k' i)
    (part_paid _ _ _ _ _ _ _ _ _ hp f g (Common.le_of_lt_succ hi))

#print axioms entry_paid
#print axioms weight_add
#print axioms part_paid
#print axioms product_paid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
