import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.NewtonTwistValuation
import IPRADerivations.Foundations.DetectionCount

/-! # Numerical allowances for the two ranges of primes

The two counts are those in the small and large prime arguments in
`Lib/Cyclotomic/OddSha.lean`. Applying the valuation estimate to a
specific family requires a bound on its size in each range. Existence
and injectivity of the evaluations are separate questions. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix

open_ipra
open LeanProofs.IPRA.Foundations.DetectionCount (indexBits small_count large_count)
open Totient (phi phi_le_self)
open Valuation (val)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N t e p c k : PTm n}

/-- Coset representatives and c further indices over the enlarged modulus. -/
theorem small_detection_count (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le two p)
    (small : Γ ⊢[PRAAx] le p (pw (N+t+num 3) two))
    (hc : Γ ⊢[PRAAx] le c (indexBits (N * pw p two))) :
    Γ ⊢[PRAAx] le (phi (N * pw p two) + c) (pw (N+t+num 3) (num 20)) := by
  refine small_count (le_trans (le_add_right _ _) (le_add_right _ _)) small ?_ (phi_le_self _) hc
  refine le_trans ?_ (Common.mul_le_mul hN (pw_le_pw two hp))
  exact le_congr (.eqRefl _) ((one_mul _).eqTrans (pw_numeral 2 2)).eqSymm (by ipra_le 1)

/-- One unit, one character and an index from zero through the valuation.
The numerical estimate itself works for every base p at least two. -/
theorem large_detection_count (hN : Γ ⊢[PRAAx] le (num 6) N) (hp : Γ ⊢[PRAAx] le two p)
    (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] le e t) :
    Γ ⊢[PRAAx] le (phi N * (phi N * succ (val p (twistFactor N e))))
      (pw (N+t+num 3) (num 20)) := by
  have fit : Γ ⊢[PRAAx] le N (N+t+num 3) := le_trans (le_add_right _ _) (le_add_right _ _)
  have count := le_trans (phi_le_self N) fit
  exact large_count (le_trans (by ipra_le 4) (le_trans hN fit)) count count
    (factor_val_le hN hp he het)

/-- If k satisfies the corresponding size bound in each range, k copies
of the valuation of this term fit in the common charge. -/
theorem detection_val_le_charge (hN : Γ ⊢[PRAAx] le (num 6) N) (hp : Γ ⊢[PRAAx] le two p)
    (he : Γ ⊢[PRAAx] le one e) (het : Γ ⊢[PRAAx] lt e t)
    (small : Γ ⊢[PRAAx] le p (pw (N+t+num 3) two) ⟶
      le k (phi (N * pw p two) + indexBits (N * pw p two)))
    (large : Γ ⊢[PRAAx] lt (pw (N+t+num 3) two) p ⟶
      le k (phi N * (phi N * succ (val p (twistFactor N e))))) :
    Γ ⊢[PRAAx] le (k * val p (term N e)) (val p (charge N t)) := by
  refine le_trans (mul_le_mul_right _ ?_) (term_val_le_charge hN hp he het)
  ipra_cases (lt_or_le (pw (N+t+num 3) two) p) as [hi,lo] with [hN,hp,he,het,small,large]
  · exact le_trans (large.impE hi) (large_detection_count hN hp he (le_of_lt het))
  · exact le_trans (small.impE lo)
      (small_detection_count (le_trans (by ipra_le 5) hN) hp lo (le_refl _))

#print axioms small_detection_count
#print axioms large_detection_count
#print axioms detection_val_le_charge

end LeanProofs.IPRA.AnalyticNumberTheory.NewtonUnitMatrix
