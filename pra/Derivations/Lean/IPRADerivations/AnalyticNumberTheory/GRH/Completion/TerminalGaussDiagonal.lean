import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussGap

/-! On the diagonal through the two selected indices, all terms except their product satisfy a common bound one digit above its valuation. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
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

def first := index p a b P N (N+M)
def second := index p a b Q M (N+M)
def place := first p a b P N M + second p a b Q N M
def term := multiply (entry P (first p a b P N M)) (entry Q (second p a b Q N M))

ipra_subst first
ipra_subst second
ipra_subst place
ipra_subst term

theorem gap (k l : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (f : Γ ⊢[PRAAx] lead p P) (g : Γ ⊢[PRAAx] lead p Q)
    (hk : Γ ⊢[PRAAx] le k N) (hl : Γ ⊢[PRAAx] le l M)
    (eq : Γ ⊢[PRAAx] place p a b P Q N M ≐ k+l)
    (ne : Γ ⊢[PRAAx] neg (k ≐ first p a b P N M)) :
    Γ ⊢[PRAAx] higher p (term p a b P Q N M) (multiply (entry P k) (entry Q l)) := by
  have x := index_ok p a b P N (N+M) hp f
  have y := index_ok p a b Q M (N+M) hp g
  unfold higher
  ipra_enter [nz] with [hp,f,g,hk,hl,eq,ne,x,y]
  have u := factors _ _ nz
  have lt₁ := tilted p a b P N (N+M) k hp f hk u.andE₁
  have lt₂ := tilted p a b Q M (N+M) l hp g hl u.andE₂
  have h := diagonal (N+M) _ _ _ _ _ _ _ _ (le_trans x.andE₁ (le_add_right _ _))
    (le_trans hk (le_add_right _ _)) ne eq lt₁ lt₂
  exact (other_product _ _ _ _ _ _ _ _ _ _ _ hp eq x.andE₂ y.andE₂ h).impE nz

theorem selected_term (hp : Γ ⊢[PRAAx] prime p) (g : Γ ⊢[PRAAx] lead p Q) :
    Γ ⊢[PRAAx] contribution P Q M (place p a b P Q N M) (first p a b P N M) ≐ term p a b P Q N M := by
  let i := first p a b P N M
  let j := second p a b Q N M
  have hj : Γ ⊢[PRAAx] le j M := (index_ok p a b Q M (N+M) hp g).andE₁
  have sub : Γ ⊢[PRAAx] monus (i+j) i ≐ j := by
    ipra_rw [add_comm i j]
    exact (congrMonus (.eqRefl _) (zero_add i).eqSymm).eqTrans
      ((monus_add_add j zero i).eqTrans (monus_zero j))
  refine (contribution_inside P Q M (i+j) i (le_add_right _ _)).eqTrans ?_
  ipra_rw [sub,padded_inside Q (succ M) j ((succ_monus_succ _ _).eqTrans hj)]

#print axioms gap
#print axioms selected_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
