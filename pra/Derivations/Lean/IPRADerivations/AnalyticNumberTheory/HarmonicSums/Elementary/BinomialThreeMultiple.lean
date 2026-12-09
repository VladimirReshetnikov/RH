import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.BinomialThree

/-!
# Multiple-exponent corollary of `(j + 1)^j ≤ 3 · j^j`

Derives `(j + 1)^F ≤ 3^c · j^F` for `F = j · c` directly from
`AnalyticNumberTheory.BinomialThree.binomial_three`, without re-proving the base-three bound.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.BinomialThreeMultiple

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.BinomialThree (binomial_three)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **`(j + 1) ^ F ≤ 3 ^ c · j ^ F`** for `F = j · c`. -/
theorem succ_pw_multiple (j c F : PTm n) (e : Γ ⊢[PRAAx] F ≐ j * c) :
    Γ ⊢[PRAAx] le (pw (succ j) F) (pw (num 3) c * pw j F) := by
  have r : Γ ⊢[PRAAx] le (pw (pw (succ j) j) c) (pw (num 3 * pw j j) c) :=
    pw_le_pw c (binomial_three j)
  have el : Γ ⊢[PRAAx] pw (pw (succ j) j) c ≐ pw (succ j) F :=
    (pw_pow (succ j) j c).eqTrans (congrAp2 powF e.eqSymm (.eqRefl (succ j)))
  have er : Γ ⊢[PRAAx] pw (num 3 * pw j j) c ≐ pw (num 3) c * pw j F :=
    (pw_mul_bases (num 3) (pw j j) c).eqTrans
      (congrMul (.eqRefl (pw (num 3) c))
        ((pw_pow j j c).eqTrans (congrAp2 powF e.eqSymm (.eqRefl j))))
  exact le_congr el er r

end LeanProofs.IPRA.AnalyticNumberTheory.BinomialThreeMultiple
