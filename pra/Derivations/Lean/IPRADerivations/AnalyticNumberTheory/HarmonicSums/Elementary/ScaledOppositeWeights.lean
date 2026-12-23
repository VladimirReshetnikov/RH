import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.OppositePlaceWeights
import IPRADerivations.Foundations.PowerTactics

/-! # A bound for the exceptional column after multiplying by the period -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeRemainderPlaceWeights

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_zero_allowance {x N b B J p L m : PTm n}
    (weight : Γ ⊢[PRAAx] N*offWeight x N b ≐ x*b)
    (hL : Γ ⊢[PRAAx] le one L) (hm : Γ ⊢[PRAAx] le one m)
    (small : Γ ⊢[PRAAx] le (p*L) x)
    (layers : Γ ⊢[PRAAx] le (p*L*succ m) N)
    (offset : Γ ⊢[PRAAx] le (N*L*(B+J)) (x*b)) :
    Γ ⊢[PRAAx] le (p*L*zeroAllowance x N b m B J) (num 3*(x*b)) := by
  have room : Γ ⊢[PRAAx] le (two*p) N := by
    ipra_le sl layers + 𝔞 (p*succ m)*sl hL + 𝔞 p*sl hm
  have middle := le_congr (.eqRefl _) weight (mul_le_mul_right (offWeight x N b) layers)
  unfold zeroAllowance
  ipra_le 𝔞 b*sl small + sl middle + sl offset + 𝔞 (L*(B+J))*sl room + 𝔞 (p*L*J)

/-- The square bound on L and the fifth-power bound on the auxiliary
rank supply both hypotheses on the multiplier for small p. -/
theorem layer_bounds {x N L m p r : PTm n}
    (hx : Γ ⊢[PRAAx] le (num 4) x) (hp : Γ ⊢[PRAAx] le (num 4*(p*p)) x)
    (period : Γ ⊢[PRAAx] le (L*L) (num 4*x))
    (aux : Γ ⊢[PRAAx] le r (num 3*pw x (num 5))) (rank : Γ ⊢[PRAAx] le m (succ r))
    (far : Γ ⊢[PRAAx] le (pw x (num 7)) N) :
    Γ ⊢[PRAAx] le (p*L) x ⋏ le (p*L*succ m) N := by
  have small : Γ ⊢[PRAAx] le (p*L) x := by
    apply Common.le_of_sq_le
    ipra_le 𝔞 (p*p)*sl period + 𝔞 x*sl hp
  have size : Γ ⊢[PRAAx] le two (pw x (num 5)) :=
    le_trans (le_trans (by ipra_le 2 : Γ ⊢[PRAAx] le two (num 4)) hx)
      (le_base_pw (Common.one_le_succ (num 4)))
  have rows : Γ ⊢[PRAAx] le (succ m) (x*pw x (num 5)) := by
    ipra_le sl rank + sl aux + sl size + 𝔞 (pw x (num 5))*sl hx
  exact .andI small (le_trans (Common.mul_le_mul small rows)
    (le_congr (by ipra_pow_eq) (.eqRefl _) far))

#print axioms layer_bounds
#print axioms scaled_zero_allowance

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeRemainderPlaceWeights
