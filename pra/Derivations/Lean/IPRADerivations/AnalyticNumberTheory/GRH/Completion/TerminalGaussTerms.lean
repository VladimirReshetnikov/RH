import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussDiagonal

/-! Cover all the other convolution terms by the same valuation bound. Terms outside the two supports count as zero, including those arising from truncated subtraction. -/

set_option autoImplicit false
set_option maxHeartbeats 1240000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (p a b P Q N M : PTm n)

def bound := barrier p (term p a b P Q N M)
ipra_subst bound

theorem part (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] lead p P) (g : Γ ⊢[PRAAx] lead p Q)
    (hk : Γ ⊢[PRAAx] le k N) (ne : Γ ⊢[PRAAx] neg (k ≐ first p a b P N M)) :
    Γ ⊢[PRAAx] TerminalWeightedLocal.weighted p (bound p a b P Q N M)
      (contribution P Q M (place p a b P Q N M) k) := by
  let j := place p a b P Q N M
  let w := bound p a b P Q N M
  ipra_cases (lt_or_le j k) as [outside,inside] with [hp,f,g,hk,ne]
  · exact TerminalWeightedLocal.congr _ (.eqRefl _) (contribution_outside _ _ _ _ _ outside)
      (TerminalWeightedLocal.empty _ _ hp)
  refine TerminalWeightedLocal.congr _ (.eqRefl _) (contribution_inside P Q M j k inside) ?_
  ipra_cases (lt_or_le M (monus j k)) as [far,ok] with [hp,f,g,hk,ne,inside]
  · refine TerminalWeightedLocal.congr _ (.eqRefl _)
      (RationalAlgebra.multiply_congr (.eqRefl _) (padded_outside Q (succ M) _ far)) ?_
    exact TerminalLocalCoefficient.transfer _ (RationalAlgebra.multiply_associative w (entry P k) scalarZero).eqSymm
      (TerminalWeightedLocal.empty _ _ hp)
  · refine TerminalWeightedLocal.congr _ (.eqRefl _)
      (RationalAlgebra.multiply_congr (.eqRefl _) (padded_inside Q _ _ ((succ_monus_succ _ _).eqTrans ok))) ?_
    exact (barrier_iff _ _ _ hp).iffMp (gap p a b P Q N M k _ hp f g hk ok (eq_add_of_le inside) ne)

theorem rest (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] lead p P) (g : Γ ⊢[PRAAx] lead p Q) :
    Γ ⊢[PRAAx] exceptAt contributionBody p (bound p a b P Q N M) (first p a b P N M)
      (succ N) (data P Q M (place p a b P Q N M)) := by
  unfold exceptAt
  ipra_enter [hi,ne] with [hp,f,g] using [subst_prime,subst_lead,subst_bound,subst_first,subst_place,subst_data]
  ipra_scope k sh Δ shifting [P,Q,M,p,a,b,N]
  exact TerminalWeightedLocal.congr _ (.eqRefl _) (contribution_body_at P' Q' M' _ k)
    (part p' a' b' P' Q' N' M' k hp f g (Common.le_of_lt_succ hi) ne)

#print axioms part
#print axioms rest

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
