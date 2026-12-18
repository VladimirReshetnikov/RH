import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGlobalScale

/-! # Comparing products of global scales with local valuation costs -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply)
open RationalPrimeValuation (value value_multiply nonzero)
open RationalPrimeValuationOrder (zle_congr zle_add zle_neg)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a b : PTm n} {s t : ZT n}

theorem RationalMatrixValuation.globalScale_lower (A m k : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] nonzero (globalScale A m k) ⋏
      zle (value p (optimalScale p A m k)) (value p (globalScale A m k)) :=
  .andI (globalScale_nonzero _ _ _) (zle_congr (optimalScale_value _ _ _ hp).andE₂.eqSymm
    (ZT.derive rfl) (globalScale_bound _ _ _ hp))

namespace RationalPrimeValuationOrder

theorem product_lower (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ zle s (value p a))
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ zle t (value p b)) :
    Γ ⊢[PRAAx] nonzero (multiply a b) ⋏ zle (s+t) (value p (multiply a b)) := by
  have v := value_multiply _ _ _ hp ha.andE₁ hb.andE₁
  exact .andI v.andE₁ (zle_congr (ZT.derive rfl) v.andE₂.eqSymm (zle_add ha.andE₂ hb.andE₂))

theorem negated_product (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] nonzero a ⋏ zle s (value p a))
    (hb : Γ ⊢[PRAAx] nonzero b ⋏ zle t (value p b)) :
    Γ ⊢[PRAAx] nonzero (multiply a b) ⋏ zle (-value p (multiply a b)) (-s-t) := by
  have h := product_lower hp ha hb
  refine .andI h.andE₁ (zle_congr (ZT.derive rfl) (ZT.derive ?_) (zle_neg h.andE₂))
  rw [ZT.toZ_neg,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_neg]
  ring

#print axioms RationalMatrixValuation.globalScale_lower
#print axioms product_lower
#print axioms negated_product

end RationalPrimeValuationOrder

end LeanProofs.IPRA.Analysis
