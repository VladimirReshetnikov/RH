import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.RationalFiniteProduct
import IPRADerivations.Core.InductTactics

/-! # A signed valuation bound for a finite product of rational codes

Zero factors are allowed. A power of the prime can absorb the sum
of the per-factor offsets, including when the common bound is negative. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7600

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalArithmetic (multiply)
open RationalFiniteProduct (product subst_product product_zero product_succ)
open RationalGaussianEmbedding (scalarOne)
open RationalPrimeSumFloor (atLeast subst_atLeast)
open RationalPrimeValuation (value nonzero value_multiply ratio value_ratio one_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem atLeast_cancel_factor {p c y : PTm n} {k : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (hc : Γ ⊢[PRAAx] nonzero c)
    (h : Γ ⊢[PRAAx] atLeast p (value p c + k) (multiply c y)) :
    Γ ⊢[PRAAx] atLeast p k y := by
  refine .impI ?_
  have mul := value_multiply p c y hp.wk hc.wk (Prf.hyp0 : (nonzero y :: Γ) ⊢[PRAAx] _)
  ipra_zle zsl (h.wk.impE mul.andE₁) with -ZT.toZ_eq mul.andE₂

private theorem start (p : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat zero*k) scalarOne := by
  have low : Γ ⊢[PRAAx] zle (ZT.ofNat zero*k) (value p scalarOne) := by
    ipra_zle 0 with ZT.toZ_eq (one_value p hp).andE₂
  exact .impI low.wk

private theorem step {p a b i : PTm n} {k : ZT n}
    (hp : Γ ⊢[PRAAx] prime p) (ih : Γ ⊢[PRAAx] atLeast p (ZT.ofNat i*k) a)
    (last : Γ ⊢[PRAAx] atLeast p k b) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat (succ i)*k) (multiply a b) :=
  atLeast_mono (by ipra_zle 0) (atLeast_multiply hp ih last)

theorem product_floor (f : PTm 2) (p N x : PTm n) (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      atLeast (Syn.shift p) ⟨Syn.shift k.pos,Syn.shift k.neg⟩ (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat N*k) (product f N x) := by
  ipra_induct_upto N using [subst_atLeast,ZT.subst_mul,ZT.subst_ofNat,subst_product]
  · ipra_rw [product_zero] using [subst_atLeast,ZT.subst_mul,ZT.subst_ofNat]
    exact start p k hp
  · ipra_step [ih,hi] with [hp] using [subst_prime,subst_atLeast,ZT.subst_mul,ZT.subst_ofNat,subst_product]
    ipra_rw [product_succ] using [subst_atLeast,ZT.subst_mul,ZT.subst_ofNat]
    exact step hp ih (terms.allOpen.wk2.impE hi)

theorem prepaid_product (f : PTm 2) (p N x w J : PTm n) (k : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (paid : Γ ⊢[PRAAx] le (N*w) J)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      atLeast (Syn.shift p) ⟨Syn.shift (k - ZT.ofNat w).pos,Syn.shift (k - ZT.ofNat w).neg⟩
        (inst2 f (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] atLeast p (ZT.ofNat N*k) (multiply (ratio p J zero) (product f N x)) := by
  have credit : Γ ⊢[PRAAx] atLeast p (ZT.ofNat J) (ratio p J zero) := by
    have e : Γ ⊢[PRAAx] ZT.eq (value p (ratio p J zero)) (ZT.ofNat J) := (value_ratio p J zero hp).andE₂
    have low : Γ ⊢[PRAAx] zle (ZT.ofNat J) (value p (ratio p J zero)) := by
      ipra_zle 0 with ZT.toZ_eq e
    exact .impI low.wk
  have prod := product_floor f p N x (k - ZT.ofNat w) hp terms
  exact atLeast_mono (by ipra_zle sl paid) (atLeast_multiply hp credit prod)

#print axioms atLeast_cancel_factor
#print axioms product_floor
#print axioms prepaid_product

end LeanProofs.IPRA.Analysis.RationalPrimeValuationOrder
