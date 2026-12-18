import IPRADerivations.Analysis.Polynomials.Products.RationalSignedWeights
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations
import IPRADerivations.Core.CertificateTactics
import IPRADerivations.Core.InductTactics

/-! # Multipliers for signed local deficits

The reciprocal of a nonzero rational clears it at every prime.
A signed prescription of local deficits thus works also when
the desired multiplier has a denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (divide reciprocal multiply_reciprocal_left)
open RationalPrimeValuation (value nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a x q : PTm n} {s t : ZT n}

namespace RationalWeightedLocal

theorem reciprocal_weight (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] nonzero x) :
    Γ ⊢[PRAAx] weighted p (reciprocal x) x :=
  RationalIntegralBuffers.transfer _ (multiply_reciprocal_left _ hx)
    (RationalIntegralBuffers.integer _ _ hp)

theorem after_scaling (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] nonzero x)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ ZT.eq (value p a) s)
    (hq : Γ ⊢[PRAAx] nonzero q ⋏ ZT.eq (value p q) t)
    (h : Γ ⊢[PRAAx] zle (s-t) (value p x)) :
    Γ ⊢[PRAAx] weightLe p a (divide q (reciprocal x)) := by
  refine weightLe_of_value hp ha (quotient_value hp hq (reciprocal_value hp (.andI hx (ZT.derive rfl)))) ?_
  ipra_zle zsl h

end RationalWeightedLocal

namespace RationalPrimeValuation

theorem prescribed_bound (f : ZT 2) (x N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (out : Γ ⊢[PRAAx] le N p ⟶ zle (f.subst ![p,x]) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] zle (f.subst ![p,x]) (value p (prescribed f x N)) := by
  ipra_cases lt_or_le p N as [hi,large] with [hp,out]
  · exact le_congr (.eqRefl _) (prescribed_at f x N hp hi).eqSymm (le_refl _)
  · ipra_zle zsl (out.impE large) with ZT.toZ_eq (prescribed_outside f x N hp large)

theorem prescribed_shift (f : ZT 2) (N : PTm 1) {Δ : List (Fm PTm 2)}
    (hp : Δ ⊢[PRAAx] prime (var 0))
    (out : Δ ⊢[PRAAx] le (Syn.shift N) (var 0) ⟶ zle f (ZT.ofNat zero)) :
    let x := Syn.shift (prescribed f (var 0) N)
    Δ ⊢[PRAAx] nonzero x ⋏ zle f (value (var 0) x) := by
  intro x
  simp only [x,Syn.shift,subst_prescribed,Syn.subst_var]
  have h := prescribed_bound f (var 1) (Syn.shift N) hp
  have e : f.subst ![var 0,var 1] = f := by
    change (⟨inst2 f.pos (var 0) (var 1),inst2 f.neg (var 0) (var 1)⟩ : ZT 2) = f
    rw [inst2_vars,inst2_vars]
  rw [e] at h
  exact .andI (prescribed_nonzero _ _ _) (h out)

#print axioms prescribed_shift
#print axioms RationalWeightedLocal.reciprocal_weight
#print axioms RationalWeightedLocal.after_scaling

end RationalPrimeValuation

end LeanProofs.IPRA.Analysis
