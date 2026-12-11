import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistOddPartSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistSquarePairFactors

/-! The bounded decoder for the square odd-part pairs of the twist
moment. The scale and all three factors are computed from the pair and
its supplied odd-part square root. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddPartPairDecoder

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddPartSquare (oddPart liftRoot scaled_odd_part_square)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistSquarePairFactors (square_pair_factors square_pair_factor_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The factor multiplying the first input in the square-pair estimate. -/
def pairScale (a b : PTm n) : PTm n := pw two (par (val two (a*b)))

theorem scale_cases (a b : PTm n) : Γ ⊢[PRAAx] (pairScale a b ≐ one) ⋎ (pairScale a b ≐ two) := by
  refine .orE (par_cases (val two (a*b))) ?_ ?_
  · exact .orI₁ ((congrAp2 powF Prf.hyp0 (.eqRefl _)).eqTrans (pw_zero two))
  · exact .orI₂ ((congrAp2 powF Prf.hyp0 (.eqRefl _)).eqTrans (pw_one two))

private theorem scale_range (a b : PTm n) : Γ ⊢[PRAAx] le one (pairScale a b) ⋏ le (pairScale a b) two := by
  refine .orE (scale_cases a b) ?_ ?_
  · exact .andI (le_congr (.eqRefl _) Prf.hyp0.eqSymm (le_refl one))
      (le_congr Prf.hyp0.eqSymm (.eqRefl _) Common.one_le_two)
  · exact .andI (le_congr (.eqRefl _) Prf.hyp0.eqSymm Common.one_le_two)
      (le_congr Prf.hyp0.eqSymm (.eqRefl _) (le_refl two))

/-- The selected scale and three positive factors determine the original
pair. The factors all lie in the common box with upper endpoint `2*N`.
The additional equality for `s*a` keeps the scaled weight exact. -/
theorem bounded_pair_decoder (a b t N : PTm n)
    (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b)
    (haN : Γ ⊢[PRAAx] le a N) (hbN : Γ ⊢[PRAAx] le b N)
    (hsq : Γ ⊢[PRAAx] oddPart (a*b) ≐ t*t) :
    let s := pairScale a b
    let c := s*a
    let r := liftRoot (a*b) t
    let d := gcd c r
    let u := quo c d
    let v := quo r d
    let g := quo d u
    Γ ⊢[PRAAx] (s ≐ one ⋎ s ≐ two) ⋏
      (a ≐ quo (g*(u*u)) s) ⋏ (b ≐ g*(v*v)) ⋏ (s*a ≐ g*(u*u)) ⋏
      le one g ⋏ le one u ⋏ le one v ⋏ le g (two*N) ⋏ le u (two*N) ⋏ le v (two*N) := by
  intro s c r d u v g
  have hs := scale_range (Γ := Γ) a b
  have square : Γ ⊢[PRAAx] c*b ≐ r*r :=
    (by dsimp only [c]; ipra_ring : Γ ⊢[PRAAx] c*b ≐ s*(a*b)).eqTrans
      (scaled_odd_part_square (a*b) t hsq)
  have positive := Common.mul_le_mul hs.andE₁ ha
  have hc : Γ ⊢[PRAAx] le one c :=
    le_congr (by ipra_ring) (.eqRefl _) positive
  have hcN : Γ ⊢[PRAAx] le c (two*N) := Common.mul_le_mul hs.andE₂ haN
  have hbBound : Γ ⊢[PRAAx] le b (two*N) :=
    le_trans hbN (le_of_eq_add (d := N) (by ipra_ring))
  have factors := square_pair_factors c b r hc hb square
  have bounds := square_pair_factor_bounds c b r (two*N) hc hb square hcN hbBound
  have decode : Γ ⊢[PRAAx] quo (g*(u*u)) s ≐ a :=
    Division.quo_eq_mul (Common.pos_of_one_le hs.andE₁) factors.andE₁.eqSymm
  exact .andI (scale_cases a b) (.andI decode.eqSymm (.andI factors.andE₂.andE₁
    (.andI factors.andE₁ (.andI factors.andE₂.andE₂.andE₁ (.andI factors.andE₂.andE₂.andE₂.andE₁
      (.andI factors.andE₂.andE₂.andE₂.andE₂ bounds))))))

#print axioms bounded_pair_decoder

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistOddPartPairDecoder
