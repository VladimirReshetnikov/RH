import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameBound

/-! # Combined loss from the forward and reverse volume bounds

The reserve and the reverse comparison each use at most an eighth
of the available exponent for their binary factors. The width condition
leaves room for the remaining place and lift costs within a third. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (wide lifts places)
open SpreadLinkReserve (reserve binary)

variable {n : ℕ} {Γ : List (Fm PTm n)} {b k f ρ : PTm n}

private theorem loss_exponent (f : PTm n) (hw : Γ ⊢[PRAAx] wide k (lifts ρ)) :
    Γ ⊢[PRAAx] le (quo k (num 8)*f+(loss k f ρ+places ρ f*lifts ρ)) (quo (k*f) (num 3)) := by
  have q := Division.mul_quo_le (x := k) (Γ := Γ) (d := num 8) (c := num 7) (.eqRefl _)
  have h : Γ ⊢[PRAAx] le (num 3*(two*quo k (num 8)+(two*ρ+one)*succ (lifts ρ))) k := by
    unfold wide lifts at hw
    unfold lifts
    ipra_le! with [hw,q]
  unfold loss places
  exact Division.le_quo_of_mul_le (c := two) (.eqRefl _)
    (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right f h))

theorem loss_bound (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b)
    (hw : Γ ⊢[PRAAx] wide k (lifts ρ)) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] le (pw two f * (two*reserve f (lifts ρ)*pw b (loss k f ρ+places ρ f*lifts ρ)))
      (pw b (quo (k*f) (num 3))) := by
  have hm : Γ ⊢[PRAAx] le one (lifts ρ) := by unfold lifts; ipra_le!
  have e : Γ ⊢[PRAAx] le (f+one) (f*(k+lifts ρ)+one) := by
    ipra_le 𝔞 f*(𝔞 k+sl hm)
  have h := le_trans (mul_le_mul_left _ (pw_le_pw_exp Common.one_le_two e))
    (binary b k f (lifts ρ) hb hw hm hf)
  refine le_trans ?_ (pw_le_pw_exp (le_trans (pw_one_le Common.one_le_two _) hb) (loss_exponent f hw))
  exact le_congr (by ipra_pow_eq) (pw_add _ _ _).eqSymm
    (mul_le_mul_right (pw b (loss k f ρ+places ρ f*lifts ρ)) h)

#print axioms loss_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
