import IPRADerivations.Analysis.Inequalities.WeightedComparison.MomentRatios
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.PrimitiveMomentGaps
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.JordanTotient

/-! # Strict moment comparisons at an arbitrary common denominator

For a sequence of moments written with denominator E, identify the
first three by the binomial combinations a₀, a₀+a₁ and a₀+2a₁+a₂.
Only two ratio comparisons are needed at the target index. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PrimitiveMoments

open_ipra
open JordanTotient (jordan moment_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {N E u v w x y z : PTm n}

/-- The first three moments, with a denominator independent of 60480. -/
structure Initial (Γ : List (Fm PTm n)) (N E u v w : PTm n) : Prop where
  large : Γ ⊢[PRAAx] le (num 6) N
  positive : Γ ⊢[PRAAx] le one E
  first : Γ ⊢[PRAAx] denom*u ≐ E*s₁ (jordan 2 N)
  second : Γ ⊢[PRAAx] denom*(u+v) ≐ E*(num 4*s₂ (jordan 2 N) (jordan 4 N))
  third : Γ ⊢[PRAAx] denom*(u+two*v+w) ≐
    E*(num 16*s₃ (jordan 2 N) (jordan 4 N) (jordan 6 N))

namespace Initial

private theorem bounds (h : Initial Γ N E u v w) :
    Γ ⊢[PRAAx] le (num 6) (jordan 2 N) ⋏
      le (jordan 2 N * jordan 2 N) (jordan 4 N) ⋏ le (jordan 2 N * jordan 4 N) (jordan 6 N) := by
  have b := moment_bounds (le_trans (by ipra_le 5) h.large)
  exact .andI (le_trans h.large b.andE₁) b.andE₂

theorem positive_pair (h : Initial Γ N E u v w) :
    Γ ⊢[PRAAx] le one u ⋏ le one v := by
  have b := h.bounds
  refine .andI ?_ ?_
  · apply Order.lt_of_mul_lt_mul_left (c := denom) (a := zero)
    ipra_le 𝔞 E * sl (first_positive b.andE₁) + sl h.positive with natEq h.first
  · apply Order.lt_of_mul_lt_mul_left (c := denom) (a := zero)
    ipra_le 𝔞 E * sl (shift_positive b.andE₁ b.andE₂.andE₁) + sl h.positive with
      natEq h.second - natEq h.first

theorem even_seed (h : Initial Γ N E u v w) :
    Γ ⊢[PRAAx] lt (num 4*s₂ (jordan 2 N) (jordan 4 N)*u) (denom*(u+two*v+w)) := by
  have b := h.bounds
  have gap := even_strict b.andE₁ b.andE₂.andE₁ b.andE₂.andE₂
  apply Order.lt_of_mul_lt_mul_left (c := denom)
  ipra_le 4 * 𝔞 E * sl gap + 4 * sl h.positive + 3 with
    𝔞 (denom : PTm n) * natEq h.third -
    4 * 𝔞 (s₂ (jordan 2 N) (jordan 4 N)) * natEq h.first

theorem odd_seed (h : Initial Γ N E u v w) :
    Γ ⊢[PRAAx] lt (u*v) (E*(v+w)) := by
  have b := h.bounds
  have gap := odd_strict b.andE₁ b.andE₂.andE₂
  apply Order.lt_of_mul_lt_mul_left (c := denom*denom)
  ipra_le 𝔞 (E*E) * sl gap + sl (Common.one_le_mul E E h.positive h.positive) with
    𝔞 (denom*E) * (natEq h.third - natEq h.second) +
    (𝔞 (E*s₁ (jordan 2 N)) - 𝔞 (denom*v)) * natEq h.first -
    𝔞 (E*s₁ (jordan 2 N)) * natEq h.second

theorem compare (h : Initial Γ N E u v w) (hx : Γ ⊢[PRAAx] le one x)
    (hy : Γ ⊢[PRAAx] le one y) (xy : Γ ⊢[PRAAx] le (v*x) (u*y))
    (yz : Γ ⊢[PRAAx] le (w*y) (v*z)) :
    Γ ⊢[PRAAx] lt (num 4*s₂ (jordan 2 N) (jordan 4 N)*x) (denom*(x+two*y+z)) ⋏
      lt (v*x+u*y) (two*(E*(y+z))) :=
  .andI (Analysis.MomentRatios.even_strict h.positive_pair.andE₂ hx xy yz h.even_seed)
    (Analysis.MomentRatios.odd_average hy xy yz h.odd_seed)

#print axioms positive_pair
#print axioms even_seed
#print axioms odd_seed
#print axioms compare

end Initial

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan.PrimitiveMoments
