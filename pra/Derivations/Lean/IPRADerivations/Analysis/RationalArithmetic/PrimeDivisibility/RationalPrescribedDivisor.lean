import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.PrescribedValuations
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalScaledProductBound

/-! # Prescribed orders with a divisor beyond the cutoff

The first factor is the reciprocal of a positive integer supported
outside the prescribed product. Its order can be negative there up
to the allowed deficit. The same integer enlarges the available
bound for the second factor. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 28500

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.IntOrder (zabs)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr qone_bounded)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDivision (divide)
open RationalFactorialIntegral (value_natCode)
open RationalGaussianEmbedding (embed embed_one scalarOne scaled_product_bound)
open RationalPrimeValuationOrder (value_divide)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p T : PTm n}

def divisorReciprocal (T : PTm n) := divide scalarOne (natCode T)

theorem prescribed_divisor (f : ZT 2) (x N : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ht : Γ ⊢[PRAAx] le one T)
    (early : Γ ⊢[PRAAx] lt p N ⟶ (val p T ≐ zero))
    (late : Γ ⊢[PRAAx] le N p ⟶ zle (f.subst ![p,x] + ZT.ofNat (val p T)) (ZT.ofNat zero)) :
    Γ ⊢[PRAAx] nonzero (divisorReciprocal T) ⋏ zle (f.subst ![p,x])
      (value p (divisorReciprocal T) + value p (prescribed f x N)) := by
  have h1 := one_value p hp
  have hT := value_natCode p T hp ht
  have h := value_divide p _ _ hp h1.andE₁ hT.andE₁
  refine .andI h.andE₁ ?_
  have eq : Γ ⊢[PRAAx] ZT.eq (value p (divisorReciprocal T)) (-ZT.ofNat (val p T)) := by
    unfold divisorReciprocal
    ipra_lc ZT.toZ_eq h.andE₂ + ZT.toZ_eq h1.andE₂ - ZT.toZ_eq hT.andE₂
  ipra_cases (lt_or_le p N) as [lo,hi] with [hp,early,late,eq]
  · ipra_zle 0 with ZT.toZ_eq eq + ZT.toZ_eq (prescribed_at f x N hp lo) -
      natEq (early.impE lo)
  ipra_zle zsl (late.impE hi) with ZT.toZ_eq eq + ZT.toZ_eq (prescribed_outside f x N hp hi)

theorem divisor_reciprocal_bound {y Z A B : PTm n}
    (ht : Γ ⊢[PRAAx] le one T) (hb : Γ ⊢[PRAAx] le one B)
    (hy : Γ ⊢[PRAAx] bounded (embed (divide y Z)) (T*A) B) :
    let u := divide (multiply (divisorReciprocal T) y) Z
    Γ ⊢[PRAAx] le (zabs (numeratorOf u)*B) (denominatorOf u*A) := by
  have h1 : Γ ⊢[PRAAx] bounded (embed scalarOne) one one :=
    bound_congr (embed_one (Γ := Γ)).eqSymm (.eqRefl one) (.eqRefl one) qone_bounded
  exact scaled_product_bound ht hb h1 hy (le_congr (one_mul A).eqSymm (.eqRefl _) (le_refl A))

#print axioms prescribed_divisor
#print axioms divisor_reciprocal_bound

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
