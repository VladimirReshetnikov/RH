import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussSurvival

/-! Transfer a price from the computed product coefficient to the selected pair of factors. Only one coefficient of the product is needed. -/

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

theorem split (X Y : ZT n) :
    Γ ⊢[PRAAx] zle X Y ⋎ zle (Y+ZT.ofNat one) X := by
  ipra_cases (lt_or_le (Y.pos+X.neg) (X.pos+Y.neg)) as [bad,good]
  · apply Prf.orI₂
    change _ ⊢[PRAAx] le (Y.pos+one+X.neg) (X.pos+(Y.neg+zero))
    change _ ⊢[PRAAx] le (succ (Y.pos+X.neg)) (X.pos+Y.neg) at bad
    ipra_le sl bad
  · exact .orI₁ good

theorem inherit_price (p a b k x y : PTm n)
    (survives : Γ ⊢[PRAAx] neg (higher p x y)) (paid : Γ ⊢[PRAAx] pays p y a b k) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero) (cost p a b k x) := by
  ipra_cases (split (ZT.ofNat zero) (value p x+ZT.ofNat k*(⟨a,b⟩ : ZT n))) as [ok,gap] with [survives,paid]
  · exact ok
  refine .botE _ (survives.impE ?_)
  unfold higher
  ipra_enter [hy] with [paid,gap]
  ipra_zle zsl (paid.impE hy) + zsl gap

variable (p a b P Q N M : PTm n)

def test :=
  let k := place p a b P Q N M
  pays p (entry (product P Q N M) k) a b k

ipra_subst test [subst_pays,subst_place,subst_product]

theorem combined (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] lead p P) (g : Γ ⊢[PRAAx] lead p Q)
    (paid : Γ ⊢[PRAAx] test p a b P Q N M) :
    Γ ⊢[PRAAx] zle (ZT.ofNat zero)
      (price p a b P (first p a b P N M)+price p a b Q (second p a b Q N M)) := by
  have e := (term_value p a b P Q N M hp f g).andE₂
  have u := inherit_price p a b (place p a b P Q N M) _ _ (survives p a b P Q N M hp f g) paid
  refine zle_congr rfl ?_ u
  unfold price cost place
  simp only [ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,IPRA.Q.mk_add,map_add,ZT.toZ_eq e]
  ring

#print axioms split
#print axioms inherit_price
#print axioms combined

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
