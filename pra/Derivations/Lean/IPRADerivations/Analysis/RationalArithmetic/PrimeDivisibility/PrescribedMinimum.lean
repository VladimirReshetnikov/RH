import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations
import IPRADerivations.Foundations.SignedCeilingRow

/-! # One rational attaining the least admissible orders

For each prime below a bound, the signed ceiling solves a linear
inequality for an integer exponent. Realize all these exponents by
one finite prime product. The second factor starts at one so that the
product can subsequently be factored without changing the test. -/

set_option autoImplicit false
set_option maxHeartbeats 750000

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.Foundations.SignedFloor (leastRow leastRow_fits leastRow_le)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalGaussianEmbedding (scalarOne)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p D m : PTm n} {X Y E C : ZT n}
  (f : ZT 2) (x N : PTm n)

theorem prescribed_fits (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (read : f.subst ![p,x] = leastRow D m X Y E C) :
    Γ ⊢[PRAAx] zle (ZT.ofNat D*(X-ZT.ofNat m*(value p (prescribed f x N) +
      value p scalarOne)-Y-E)) C := by
  have ord := prescribed_at f x N hp hi
  rw [read] at ord
  have fit := leastRow_fits D m X Y E C hd hm
  ipra_zle zsl fit with 𝔞 (D*m)*(ZT.toZ_eq ord + ZT.toZ_eq (one_value p hp).andE₂)

theorem prescribed_minimal {a : ZT n} (hp : Γ ⊢[PRAAx] prime p) (hi : Γ ⊢[PRAAx] lt p N)
    (hd : Γ ⊢[PRAAx] le one D) (hm : Γ ⊢[PRAAx] le one m)
    (read : f.subst ![p,x] = leastRow D m X Y E C)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat D*(X-ZT.ofNat m*a-Y-E)) C) :
    Γ ⊢[PRAAx] zle (value p (prescribed f x N)) a := by
  have ord := prescribed_at f x N hp hi
  rw [read] at ord
  refine IntOrder.zle_congr (ZT.toZ_eq ord).symm rfl ?_
  exact leastRow_le D m X Y E C a hd hm (by ipra_zle zsl fit)

#print axioms prescribed_fits
#print axioms prescribed_minimal

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
