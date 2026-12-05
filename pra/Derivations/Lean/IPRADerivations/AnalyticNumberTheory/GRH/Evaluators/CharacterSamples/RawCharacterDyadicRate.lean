import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.CharacterSamples.RawCharacterRightStripTail

/-! Dyadic decay of the original root weight in terms of its margin
from real part one, independent of how the rational exponent is written. -/

set_option autoImplicit false
namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterDyadicRate

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A denominator-independent margin. For ratio at least 3/2, rate two
works on every presentation a/b. -/
def gap (rate a b : PTm n) : Fm PTm n := le b a ⋏ le (succ rate*b) (rate*a)
ipra_subst gap [subst_le,PTm.subst_mul,PTm.subst_succ]


theorem weight (r rate K a b N : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (hgap : Γ ⊢[PRAAx] gap rate a b) (hN : Γ ⊢[PRAAx] le (unit (r*rate)) N) :
    Γ ⊢[PRAAx] le ((N*unit r)*rootWeight K a b N) (unit K) := by
  let g := monus a b
  have ex := eq_add_of_le hgap.andE₁
  have left : Γ ⊢[PRAAx] succ rate*b ≐ b+rate*b := by ipra_ring
  have right : Γ ⊢[PRAAx] rate*a ≐ rate*g+rate*b :=
    (congrMul (.eqRefl rate) ex).eqTrans (by ipra_ring)
  have width : Γ ⊢[PRAAx] le b (rate*g) := le_of_add_le_add_right (le_congr left right hgap.andE₂)
  have exponents : Γ ⊢[PRAAx] le (r*b) ((r*rate)*g) := le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left r width)
  have step : Γ ⊢[PRAAx] le (pw (unit r) b) (pw (unit (r*rate)) g) :=
    le_congr (pw_pow two r b).eqSymm (pw_pow two (r*rate) g).eqSymm (pw_le_pw_exp (Common.one_le_succ one) exponents)
  apply RawCharacterRightStripTail.weight_of_power _ _ _ _ _ hb
  exact le_congr (pw_mul_bases N (unit r) b).eqSymm
    ((pw_add N b g).eqSymm.eqTrans (congrAp2 powF ex.eqSymm (.eqRefl N)))
    (mul_le_mul_left (pw N b) (le_trans step (pw_le_pw g hN)))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RawCharacterDyadicRate
