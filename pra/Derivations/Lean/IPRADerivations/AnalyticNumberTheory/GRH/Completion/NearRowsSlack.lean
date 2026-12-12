import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsNodes
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Foundations.PowerTactics

/-! Transfer a near estimate between two clocks. Doubling the order
on the moving source permits an additive error of 1/k in the positive
remainder at cutoff k. The two denominators may differ. -/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsSlack

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def power (k t D E : PTm n) :=
  le (pw k t * pw E (two*t)) (pw D (two*t) * k)

ipra_subst power

/-- Square the desired estimate. The spare factor k absorbs the
fourth power of the doubling factor raised to order t. -/
theorem twice (k t D E H G : PTm n)
    (large : Γ ⊢[PRAAx] le (pw two (two*(two*t))) k)
    (pos : Γ ⊢[PRAAx] le one D)
    (dom : Γ ⊢[PRAAx] le (D*G) (H*(two*E)))
    (bound : Γ ⊢[PRAAx] power k (two*t) D E) :
    Γ ⊢[PRAAx] power k t H G := by
  unfold power at bound ⊢
  apply Common.le_of_sq_le
  let w := two*(two*t)
  apply Common.mul_cancel_le (pw_one_le pos w)
  have first := mul_le_mul_left (pw k (two*t)) (pw_le_pw w dom)
  have last := mul_le_mul_left (pw H w) (Common.mul_le_mul bound large)
  refine le_trans (le_congr (by ipra_pow_eq using [w]) (.eqRefl _) first) ?_
  exact le_congr (by ipra_pow_eq using [w]) (by ipra_pow_eq using [w]) last

/-- Compare G/H with E/D + 1/k after clearing denominators. -/
theorem transfer (k t D E H G : PTm n)
    (large : Γ ⊢[PRAAx] le (pw two (two*(two*t))) k)
    (pos : Γ ⊢[PRAAx] le one D)
    (close : Γ ⊢[PRAAx] le (k*(D*G)) (H*(k*E+D)))
    (bound : Γ ⊢[PRAAx] power k (two*t) D E) :
    Γ ⊢[PRAAx] power k t H G := by
  have hk := le_trans (pw_one_le Common.one_le_two _) large
  ipra_rcases le_total (k*E) D as small | big with *
  · refine twice k t k one H G large hk ?_ ?_
    · apply Common.mul_cancel_le pos
      ipra_le! with [close,mul_le_mul_left H small]
    · unfold power
      ipra_pow_le with [hk]
  · refine twice k t D E H G large pos ?_ bound
    apply Common.mul_cancel_le hk
    ipra_le! with [close,mul_le_mul_left H big]

#print axioms twice
#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsSlack
