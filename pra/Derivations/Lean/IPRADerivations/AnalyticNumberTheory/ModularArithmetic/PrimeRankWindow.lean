import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.GeometricBaseChoice
import IPRADerivations.AnalyticNumberTheory.Primes.Bertrand.BertrandRank

/-! # Two bases in the dyadic window for a prime auxiliary rank

The same exponent s controls both the spacing and the upper bound
on the bases. A prime above x^5 fits with room for the separation
argument when x^11 ≤ 2^s and each base has at most 22x bits. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues

open_ipra exports
open BertrandRank (primeRank primeRank_spec)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x s a b r ℓ : PTm n}

theorem rank_window (hx : Γ ⊢[PRAAx] le (num 66) x)
    (hr : Γ ⊢[PRAAx] le r (num 3*pw x (num 5)))
    (hs : Γ ⊢[PRAAx] le (pw x (num 11)) (pw two s))
    (hb : Γ ⊢[PRAAx] le b (pw two (num 22*x))) :
    Γ ⊢[PRAAx] lt (succ r) (pw two s) ⋏ le (pw b r) (pw two (pw two s)) := by
  have h := le_trans (Common.one_le_succ _) hx
  have m : Γ ⊢[PRAAx] le (num 5) x := le_trans (by ipra_le!) hx
  have l : Γ ⊢[PRAAx] le (num 5*pw x (num 5)) (pw x (num 6)) :=
    le_congr (mul_comm _ _) (pw_succ _ _).eqSymm (mul_le_mul_left _ m)
  have k : Γ ⊢[PRAAx] le ((num 22*x)*r) (pw x (num 7)) := by
    refine le_trans (mul_le_mul_left _ hr) ?_
    have u := mul_le_mul_left (pw x (num 6)) hx
    ipra_rw [pw_succ x (num 6)]
    exact le_congr (by
      ipra_rw [pw_succ x (num 5)]
      ipra_ring) (.eqRefl _) u
  refine .andI (le_trans ?_ (le_trans l (le_trans (pw_le_pw_exp h (by ipra_le!)) hs))) ?_
  · ipra_le! with [hr,pw_one_le h (num 5)]
  exact le_trans (pw_le_pw r hb) (le_congr (pw_pow _ _ _).eqSymm (.eqRefl _)
    (pw_le_pw_exp Common.one_le_two (le_trans k (le_trans (pw_le_pw_exp h (by ipra_le!)) hs))))

theorem prime_rank_base (hx : Γ ⊢[PRAAx] le (num 66) x)
    (hs : Γ ⊢[PRAAx] le (pw x (num 11)) (pw two s))
    (hp : Γ ⊢[PRAAx] le two ℓ) (less : Γ ⊢[PRAAx] lt a b) (hb : Γ ⊢[PRAAx] le two b)
    (top : Γ ⊢[PRAAx] le b (pw two (num 22*x)))
    (ra : Γ ⊢[PRAAx] rem a (pw two (two*s+s)) ≐ one)
    (rb : Γ ⊢[PRAAx] rem b (pw two (two*s+s)) ≐ one) :
    Γ ⊢[PRAAx] suitable a (primeRank x) ℓ ⋎ suitable b (primeRank x) ℓ := by
  have rank := (primeRank_spec x (le_trans (Common.one_le_succ _) hx)).andE₂
  have win := rank_window hx rank.andE₁ hs top
  exact choose_base rank.andE₂.andE₁.andE₁ rank.andE₂.andE₂ win.andE₁ hp less hb win.andE₂ ra rb

#print axioms rank_window
#print axioms prime_rank_base

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.GeometricResidues
