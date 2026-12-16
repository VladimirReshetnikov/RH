import IPRADerivations.Foundations.PowerTactics

/-! # A cubic bound for the squared level gauge

A term discriminant and a leading minor give two possible bounds on the
maximum. The minor carries an extra level factor. The positive denominator
can be dropped before absorbing both the level and the rank costs. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges

open_ipra

variable {a : ℕ} {Γ : List (Fm PTm a)}
variable {M b n f T j G N den maximum : PTm a}

private theorem exponent (f : PTm a) (hn : Γ ⊢[PRAAx] le (num 376) n)
    (hj : Γ ⊢[PRAAx] le j n) :
    Γ ⊢[PRAAx] le (num 23*(two*j*f)+(num 60*n*f+num 270*pw n two*f)) (pw n (num 3)*f) := by
  have hp : Γ ⊢[PRAAx] le one n := by ipra_le! with [hn]
  have cube : Γ ⊢[PRAAx] pw n (num 3) ≐ n*n*n := by ipra_pow_eq
  ipra_rw [cube,Common.pw_two]
  ipra_le 𝔞 f*(𝔞 n*𝔞 n*sl hn + 106*𝔞 n*sl hp + 46*sl hj)

theorem gauge_bound (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le (num 376) n)
    (hj : Γ ⊢[PRAAx] le j n) (hm : Γ ⊢[PRAAx] le M (pw b (num 23)))
    (h : Γ ⊢[PRAAx] le G (pw (pw M (two*j*f)*
      (pw b (num 60*n*f)*pw b (num 270*pw n two*f)*T)) two)) :
    Γ ⊢[PRAAx] le G (pw (pw b (pw n (num 3)*f)*T) two) := by
  refine le_trans h (pw_le_pw two ?_)
  refine le_trans (mul_le_mul_right _ (pw_le_pw (two*j*f) hm)) ?_
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_right T (pw_le_pw_exp hb (exponent f hn hj)))

theorem gauge_input (hb : Γ ⊢[PRAAx] le one b) (hden : Γ ⊢[PRAAx] le one den)
    (hN : Γ ⊢[PRAAx] le N (pw b (num 60*n)))
    (bounds : Γ ⊢[PRAAx] le maximum (pw b (num 270*pw n two*f)) ⋎
      le maximum (pw N f*pw b (num 270*pw n two*f)))
    (cleared : Γ ⊢[PRAAx] le (G*pw den two) (pw (pw M (two*j*f)*maximum*T) two)) :
    Γ ⊢[PRAAx] le G (pw (pw M (two*j*f)*
      (pw b (num 60*n*f)*pw b (num 270*pw n two*f)*T)) two) := by
  have hmax : Γ ⊢[PRAAx] le maximum (pw b (num 60*n*f)*pw b (num 270*pw n two*f)) := by
    refine .orE bounds ?_ ?_
    · exact le_trans Prf.hyp0 (le_congr (one_mul _) (.eqRefl _)
        (mul_le_mul_right _ (pw_one_le hb.wk _)))
    · exact le_trans Prf.hyp0 (mul_le_mul_right _
        (le_congr (.eqRefl _) (pw_pow _ _ _) (pw_le_pw f hN.wk)))
  have drop := le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left G (pw_one_le hden two))
  refine le_trans (le_trans drop cleared) (pw_le_pw two ?_)
  exact le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _)
    (mul_le_mul_left _ (mul_le_mul_right T hmax))

theorem gauge_bound_of_cleared (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le (num 376) n)
    (hj : Γ ⊢[PRAAx] le j n) (hm : Γ ⊢[PRAAx] le M (pw b (num 23)))
    (hden : Γ ⊢[PRAAx] le one den) (hN : Γ ⊢[PRAAx] le N (pw b (num 60*n)))
    (bounds : Γ ⊢[PRAAx] le maximum (pw b (num 270*pw n two*f)) ⋎
      le maximum (pw N f*pw b (num 270*pw n two*f)))
    (cleared : Γ ⊢[PRAAx] le (G*pw den two) (pw (pw M (two*j*f)*maximum*T) two)) :
    Γ ⊢[PRAAx] le G (pw (pw b (pw n (num 3)*f)*T) two) :=
  gauge_bound hb hn hj hm (gauge_input hb hden hN bounds cleared)

#print axioms gauge_bound
#print axioms gauge_input
#print axioms gauge_bound_of_cleared

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Gauges
