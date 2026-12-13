import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussMultiplication

/-! Weighted Gauss lemma on the actual rational coefficient lists, stored leading coefficient first. For two leading units the whole product, the two factors, and one selected product coefficient give equivalent tests. -/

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

theorem all_product (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] allPaid p a b P N) (g : Γ ⊢[PRAAx] allPaid p a b Q M) :
    Γ ⊢[PRAAx] allPaid p a b (product P Q N M) (N+M) := by
  unfold allPaid
  ipra_enter [hk] with [hp,f,g] using [subst_prime,subst_allPaid,subst_product,subst_pays]
  exact product_paid _ _ _ _ _ _ _ _ hp f g hk

theorem gauss (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] lead p P) (g : Γ ⊢[PRAAx] lead p Q) :
    Γ ⊢[PRAAx] Fm.iff (allPaid p a b (product P Q N M) (N+M))
      (allPaid p a b P N ⋏ allPaid p a b Q M) := by
  refine .andI (.impI (descent _ _ _ _ _ _ _ hp.wk f.wk g.wk .hyp0)) ?_
  ipra_enter [h] with [hp]
  exact all_product _ _ _ _ _ _ _ hp h.andE₁ h.andE₂

theorem single (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] lead p P) (g : Γ ⊢[PRAAx] lead p Q) :
    Γ ⊢[PRAAx] Fm.iff (test p a b P Q N M) (allPaid p a b (product P Q N M) (N+M)) := by
  refine .andI ?_ ?_
  · ipra_enter [h] with [hp,f,g]
    have fg := factors_of_test _ _ _ _ _ _ _ hp f g h
    exact all_product _ _ _ _ _ _ _ hp fg.andE₁ fg.andE₂
  · ipra_enter [h] with [hp,f,g]
    exact entry_paid _ _ _ _ _ _ h (in_range p a b P Q N M hp f g)

theorem gauss_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 7
    (let u := var 0; let c := var 1; let d := var 2; let A := var 3; let B := var 4
     let n := var 5; let m := var 6
     prime u ⟶ lead u A ⟶ lead u B ⟶
       Fm.iff (allPaid u c d (product A B n m) (n+m)) (allPaid u c d A n ⋏ allPaid u c d B m) ⋏
       Fm.iff (test u c d A B n m) (allPaid u c d (product A B n m) (n+m))) := by
  apply closeUniv
  ipra_enter [hp,f,g]
  exact .andI (gauss _ _ _ _ _ _ _ hp f g) (single _ _ _ _ _ _ _ hp f g)

#print axioms all_product
#print axioms gauss
#print axioms single
#print axioms gauss_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
