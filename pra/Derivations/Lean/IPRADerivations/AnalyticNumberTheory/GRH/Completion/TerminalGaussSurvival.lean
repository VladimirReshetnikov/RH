import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGaussTerms

/-! At the chosen product coefficient the unique least term cannot disappear or gain a digit. This applies to the actual polynomial product producer. -/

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

theorem in_range (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] lead p P) (g : Γ ⊢[PRAAx] lead p Q) :
    Γ ⊢[PRAAx] le (place p a b P Q N M) (N+M) :=
  add_le_add₂ (index_ok p a b P N (N+M) hp f).andE₁ (index_ok p a b Q M (N+M) hp g).andE₁

theorem term_value (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] lead p P) (g : Γ ⊢[PRAAx] lead p Q) :
    let i := first p a b P N M
    let j := second p a b Q N M
    let z := term p a b P Q N M
    Γ ⊢[PRAAx] nonzero z ⋏ ZT.eq (value p z) (value p (entry P i)+value p (entry Q j)) :=
  value_multiply _ _ _ hp (index_ok p a b P N (N+M) hp f).andE₂
    (index_ok p a b Q M (N+M) hp g).andE₂

private theorem absurd_step (x : ZT n) (h : Γ ⊢[PRAAx] zle (x+ZT.ofNat one) x) :
    Γ ⊢[PRAAx] Fm.bot := by
  have contra : Γ ⊢[PRAAx] zle (ZT.ofNat one) (ZT.ofNat zero) := by ipra_zle zsl h
  exact lt_zero_absurd _ (le_congr (add_zero _) (zero_add _) contra)

theorem survives (hp : Γ ⊢[PRAAx] prime p) (f : Γ ⊢[PRAAx] lead p P) (g : Γ ⊢[PRAAx] lead p Q) :
    Γ ⊢[PRAAx] neg (higher p (term p a b P Q N M)
      (entry (product P Q N M) (place p a b P Q N M))) := by
  let i := first p a b P N M
  let k := place p a b P Q N M
  let z := term p a b P Q N M
  have hi : Γ ⊢[PRAAx] lt i (succ N) :=
    (succ_monus_succ _ _).eqTrans (index_ok p a b P N (N+M) hp f).andE₁
  have hk := in_range p a b P Q N M hp f g
  have imp := (isolate _ _ _ _ _ _ hp (rest p a b P Q N M hp f g)).impE hi
  have eq := (contribution_body_at P Q M k i).eqTrans (selected_term p a b P Q N M hp g)
  have nz := (term_value p a b P Q N M hp f g).andE₁
  ipra_enter [bad] with [hp,hk,imp,eq,nz]
  have high := (barrier_iff _ _ _ hp).iffMp bad
  have full := TerminalWeightedLocal.congr _ (.eqRefl _) (product_lookup P Q N M k hk).eqSymm high
  have here := TerminalWeightedLocal.congr _ (.eqRefl _) eq.eqSymm (imp.impE full)
  have loop := ((barrier_iff p z z hp).iffMpr here).impE nz
  exact absurd_step _ loop

#print axioms in_range
#print axioms term_value
#print axioms survives

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGauss
