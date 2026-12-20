import IPRADerivations.Combinatorics.BinomialTwo
import IPRADerivations.Foundations.PowerTactics

/-! # Binomial weights for the affine substitution `z = (4 + v)/8`

The coefficient of `v^i` in `z^e` is `chartNumerator e i / 8^e`.
The bound on the numerator controls truncated rows. The factorial identity
is the same for reading a translated power and for translating an exponential
coefficient at a single node. Both calculations use natural numbers here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.ChartWeights

open_ipra
open Products (fact)
open LeanProofs.IPRA.Combinatorics.Vandermonde (gb)
open LeanProofs.IPRA.Combinatorics.BinomialTwo (bt bt_at binomial_two)
open LeanProofs.IPRA.Combinatorics.Binomial (binom bden)
open LeanProofs.IPRA.Combinatorics.BinomialIdentities (binom_eq)
open LeanProofs.IPRA.Combinatorics.Stirling (gle_of_le)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A single term is bounded by the full binomial sum, `C(M,k) X^k Y^(M-k) ≤ (X+Y)^M` for `k ≤ M`. -/
theorem binom_term {k M : PTm n} (X Y : PTm n) (hk : Γ ⊢[PRAAx] le k M) :
    Γ ⊢[PRAAx] le (gb M k*pw X k*pw Y (monus M k)) (pw (X+Y) M) :=
  le_congr (bt_at k M X Y) (binomial_two M X Y)
    (term_le_sum bt (x := pairT M (pairT X Y)) (Common.lt_succ_of_le hk))

/-- The guarded numerator `C(e,i) 4^(e-i)`, zero if `i > e`. -/
def chartNumerator (e i : PTm n) : PTm n := gb e i*pw (num 4) (monus e i)
ipra_subst chartNumerator

/-- `C(e,i) 4^(e-i) · 4^i ≤ 8^e` for `i ≤ e`. -/
theorem numerator_cap (e i : PTm n) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] le (chartNumerator e i*pw (num 4) i) (pw (num 8) e) :=
  le_congr (by unfold chartNumerator; ipra_ring) (by ipra_pow_eq) (binom_term (num 4) (num 4) hi)

/-- `l < S ∸ i` gives `i + l < S`. -/
theorem offset_range {l S i : PTm n} (hl : Γ ⊢[PRAAx] lt l (monus S i)) : Γ ⊢[PRAAx] lt (i+l) S := by
  refine .orE (le_total i S) ?_ ?_
  · have split : (le i S :: Γ) ⊢[PRAAx] S ≐ i+monus S i := eq_add_of_le Prf.hyp0
    ipra_le! with [split, hl.wk]
  · have bad : (le S i :: Γ) ⊢[PRAAx] le (succ l) zero :=
      le_congr (.eqRefl _) (Prf.hyp0 : (le S i :: Γ) ⊢[PRAAx] monus S i ≐ zero) hl.wk
    exact succ_ne_zero' _ ((monus_zero (succ l)).eqSymm.eqTrans bad)

/-- On and below the diagonal the guard is one. -/
theorem numerator_of_le (e i : PTm n) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] chartNumerator e i ≐ binom e i*pw (num 4) (monus e i) :=
  congrMul ((congrMul (gle_of_le hi) (.eqRefl _)).eqTrans (one_mul _)) (.eqRefl _)

/-- Clear the factorial and dyadic denominators of the translated exponential term. -/
theorem denominator_factor (e i : PTm n) (hi : Γ ⊢[PRAAx] le i e) :
    Γ ⊢[PRAAx] fact e*pw (num 8) e ≐
      (pw (num 8) i*(fact i*(fact (monus e i)*pw two (monus e i))))*chartNumerator e i := by
  have h8 : Γ ⊢[PRAAx] pw (num 8) e ≐ pw (num 8) i*(pw two (monus e i)*pw (num 4) (monus e i)) := by
    ipra_pow_eq with [eq_add_of_le hi]
  refine (congrMul (binom_eq hi) h8).eqTrans ?_
  unfold bden
  ipra_rw [numerator_of_le e i hi]
  ipra_ring

#print axioms numerator_cap
#print axioms offset_range
#print axioms denominator_factor

end LeanProofs.IPRA.Analysis.ChartWeights
