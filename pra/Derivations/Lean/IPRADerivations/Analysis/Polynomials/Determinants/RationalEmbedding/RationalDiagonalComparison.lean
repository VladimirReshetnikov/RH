import IPRADerivations.Analysis.Polynomials.Determinants.RationalEmbedding.RationalDiagonalPrice
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.AbsoluteComparison

/-! # Comparing two pairs of finite prescribed factors

Only the sum of the two exponents matters, since each scale is used
the same number of times. Above the common cutoff both products have
zero valuation, independently of their exponent programs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalPrimeValuation (value prescribed subst_prescribed prescribed_nonzero absCross absCross_le)
open RationalPrimeValuationOrder (zle_congr zle_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : PTm n} (f g a b : ZT 2) (x N k : PTm n)

def pairedAmount (f g : ZT 2) (x N k : PTm n) :=
  amount (prescribed f x N) (prescribed g x N) k

ipra_subst pairedAmount [subst_amount,subst_prescribed]

theorem amount_compare_at (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] lt p N ⟶
      zle (f.subst ![p,x] + g.subst ![p,x]) (a.subst ![p,x] + b.subst ![p,x])) :
    Γ ⊢[PRAAx] zle (value p (pairedAmount f g x N k)) (value p (pairedAmount a b x N k)) := by
  ipra_cases lt_or_le p N as [early,late] with [hp,h]
  · refine zle_congr (amount_prescribed f g x N k hp early).eqSymm
      (amount_prescribed a b x N k hp early).eqSymm ?_
    ipra_zle 𝔞 k * zsl (h.impE early)
  · exact zle_congr (amount_outside f g x N k hp late).eqSymm
      (amount_outside a b x N k hp late).eqSymm (zle_refl _)

theorem amount_compare (h : Γ ⊢[PRAAx] Fm.all (prime (var 0) ⟶ lt (var 0) (Syn.shift N) ⟶
    zle (f.subst ![var 0,Syn.shift x] + g.subst ![var 0,Syn.shift x])
      (a.subst ![var 0,Syn.shift x] + b.subst ![var 0,Syn.shift x]))) :
    let u := pairedAmount f g x N k
    let v := pairedAmount a b x N k
    Γ ⊢[PRAAx] le (absCross u v) (absCross v u) := by
  intro u v
  refine absCross_le (amount_nonzero _ (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _))
    (amount_nonzero _ (prescribed_nonzero _ _ _) (prescribed_nonzero _ _ _)) ?_
  ipra_enter [hp] using [u,v,subst_pairedAmount]
  exact amount_compare_at _ _ _ _ _ _ _ hp (h.allOpen.wk.impE hp)

#print axioms amount_compare

end LeanProofs.IPRA.Analysis.RationalPolynomialDiagonal
