import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussInheritance

/-! Weighted Gauss descent for two polynomials whose leading coefficients are units at p. One test on the actual product buys every coefficient of both factors. -/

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

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (p a b P Q N M : PTm n)

def allPaid := Fm.all (le (var 0) (Syn.shift N) ⟶
  pays (Syn.shift p) (entry (Syn.shift P) (var 0)) (Syn.shift a) (Syn.shift b) (var 0))

ipra_subst allPaid [subst_pays,Syn.shift_subst,Syn.subst_shift]

theorem from_minimum (m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] lead p P) (cap : Γ ⊢[PRAAx] le N m)
    (paid : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (price p a b P (index p a b P N m))) :
    Γ ⊢[PRAAx] allPaid p a b P N := by
  unfold allPaid pays
  ipra_enter [hl,nz] with [hp,f,cap,paid] using [subst_lead,subst_prime,subst_price,subst_index]
  exact PolynomialBisection.zle_trans paid (minimum _ _ _ _ _ _ _ hp f cap hl nz)

theorem factors_of_test (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] lead p P)
    (g : Γ ⊢[PRAAx] lead p Q) (paid : Γ ⊢[PRAAx] test p a b P Q N M) :
    Γ ⊢[PRAAx] allPaid p a b P N ⋏ allPaid p a b Q M := by
  have sum := combined p a b P Q N M hp f g paid
  have left := nonpositive p a b P N (N+M) hp f (le_add_right _ _)
  have right := nonpositive p a b Q M (N+M) hp g (le_add_left _ _)
  unfold first second at sum
  refine .andI (from_minimum p a b P N (N+M) hp f (le_add_right _ _) ?_)
    (from_minimum p a b Q M (N+M) hp g (le_add_left _ _) ?_)
  · ipra_zle zsl sum + zsl right
  · ipra_zle zsl sum + zsl left

theorem descent (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] lead p P)
    (g : Γ ⊢[PRAAx] lead p Q)
    (paid : Γ ⊢[PRAAx] allPaid p a b (product P Q N M) (N+M)) :
    Γ ⊢[PRAAx] allPaid p a b P N ⋏ allPaid p a b Q M := by
  have hk := in_range p a b P Q N M hp f g
  refine factors_of_test _ _ _ _ _ _ _ hp f g ?_
  unfold test
  ipra_elim paid at (place p a b P Q N M) with [hk] using [allPaid,subst_pays]

#print axioms from_minimum
#print axioms factors_of_test
#print axioms descent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
