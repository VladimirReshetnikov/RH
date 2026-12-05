import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterPrunedSampling
import IPRADerivations.Foundations.NumeralPrimes

/-! Fixed arithmetic budgets for the literal character prefix at stage 36.
The comparison cost is read at its original height argument one. -/
set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateBudget
open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open RawCharacterPrunedSampling (comparisonCost shortCutoff)
open RawCharacterCofinalTail (cost)
variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev Value (Γ : List (Fm PTm n)) (x : PTm n) (v : ℕ) := Γ ⊢[PRAAx] x ≐ num v
private theorem mulValue {x y : PTm n} {a b : ℕ} (hx : Value Γ x a) (hy : Value Γ y b) :
    Value Γ (x*y) (a*b) := (congrMul hx hy).eqTrans (Foundations.NumeralPrimes.num_mul a b)
private theorem addValue {x y : PTm n} {a b : ℕ} (hx : Value Γ x a) (hy : Value Γ y b) :
    Value Γ (x+y) (a+b) := by
  apply (congrAdd hx hy).eqTrans
  apply deriveNat
  ipra_simps
  exact (Nat.cast_add a b).symm
private theorem lit (v : ℕ) : Value Γ (num v : PTm n) v := .eqRefl _
private theorem value_le {x y : PTm n} {a b : ℕ} (hx : Value Γ x a) (hy : Value Γ y b) (h : a ≤ b) :
    Γ ⊢[PRAAx] le x y := le_congr hx.eqSymm hy.eqSymm (Foundations.NumeralPrimes.num_le h)

/-- Read every factor in the compiled cost at the largest supported modulus. -/
theorem comparison_at_twelve : Γ ⊢[PRAAx] comparisonCost (num 12 : PTm n) one ≐ num 125741257 := by
  have power := pw_numeral (Γ := Γ) (n := n) 3 8
  have prod := addValue (mulValue (lit 2) power) (lit 2)
  have row := addValue (mulValue prod (lit 3)) (mulValue power (lit 1))
  have weight := mulValue power (lit 3)
  have multiplier := mulValue (Γ := Γ) (lit 3) (lit 12)
  have left := mulValue (lit 2) (mulValue (lit 12) (addValue power (lit 1)))
  have right := addValue (lit 3) (mulValue multiplier (addValue (mulValue (lit 9) (lit 1)) (lit 2)))
  have cofinal := addValue (mulValue left right) (mulValue (lit 3) multiplier)
  exact addValue (addValue (lit 1) (mulValue (lit 2) cofinal)) (addValue row weight)

theorem cost_budget (q : PTm n) (small : Γ ⊢[PRAAx] le q (num 12)) :
    Γ ⊢[PRAAx] le (num 512*comparisonCost q one) (unit (num 36)) := by
  have triple := mul_le_mul_left (num 3) small
  have left := mul_le_mul_left two (mul_le_mul_right (pw (num 3) (num 8)+one) small)
  have right := add_le_add_left (num 3) (mul_le_mul_right (num 9*one+two) triple)
  have cofinal : Γ ⊢[PRAAx] le (cost q one) (cost (num 12) one) :=
    add_le_add₂ (Common.mul_le_mul left right) (mul_le_mul_left (num 3) triple)
  have comparison : Γ ⊢[PRAAx] le (comparisonCost q one) (comparisonCost (num 12) one) :=
    add_le_add_right _ (add_le_add_left one (mul_le_mul_left two cofinal))
  exact le_trans (mul_le_mul_left (num 512) comparison)
    (value_le (mulValue (lit 512) comparison_at_twelve) (pw_numeral 2 36) (by decide))

theorem cutoff_at (q : PTm n) : Γ ⊢[PRAAx] shortCutoff q (num 36) ≐ q*unit (num 72) :=
  congrMul (.eqRefl q) (congrAp2 powF (by ipra_ring : Γ ⊢[PRAAx] two*num 36 ≐ num 72) (.eqRefl two))

theorem cutoff_bound (q : PTm n) (small : Γ ⊢[PRAAx] le q (num 12)) :
    Γ ⊢[PRAAx] le (shortCutoff q (num 36)) (unit (num 76)) :=
  le_congr (cutoff_at q).eqSymm (.eqRefl _) (le_trans (mul_le_mul_right (unit (num 72)) small)
    (value_le (mulValue (lit 12) (pw_numeral 2 72)) (pw_numeral 2 76) (by decide)))

theorem row_budget (q : PTm n) (small : Γ ⊢[PRAAx] le q (num 12)) :
    Γ ⊢[PRAAx] le (num 512*(shortCutoff q (num 36)*two)) (unit (num 86)) :=
  le_trans (mul_le_mul_left (num 512) (mul_le_mul_right two (cutoff_bound q small)))
    (value_le (mulValue (lit 512) (mulValue (pw_numeral 2 76) (lit 2))) (pw_numeral 2 86) (by decide))

theorem phase_room : Γ ⊢[PRAAx] le (num 3*num 76*unit (num 86) : PTm n) (unit (num 94)) :=
  value_le (mulValue (mulValue (lit 3) (lit 76)) (pw_numeral 2 86)) (pw_numeral 2 94) (by decide)

theorem sample_budget : Γ ⊢[PRAAx] le (num 384*unit (num 72)+one : PTm n) (unit (num 86)) :=
  value_le (addValue (mulValue (lit 384) (pw_numeral 2 72)) (lit 1)) (pw_numeral 2 86) (by decide)

theorem weight_budget : Γ ⊢[PRAAx] le (num 128*unit (num 72) : PTm n) (unit (num 86)) :=
  value_le (mulValue (lit 128) (pw_numeral 2 72)) (pw_numeral 2 86) (by decide)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SmallOrdinateBudget
