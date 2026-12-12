import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkDimensions
import IPRADerivations.Foundations.PowerTactics

/-! The lower endpoint of the auxiliary prime interval, cleared of
roots and denominators. P/Q estimates the product of the m-th powers
of the weights and the normalized discriminant contribution. -/

set_option autoImplicit false
set_option maxHeartbeats 430000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def places (ρ f : PTm n) := (two*ρ+one)*f

def level (b M N f ρ P Q : PTm n) :=
  le (pw (pw M (places ρ f)*P) two) (pw N (two*f)*pw b (num 15*f)*pw Q two)

ipra_subst places
ipra_subst level

theorem fourth (b M N k f ρ P Q : PTm n) (e : Γ ⊢[PRAAx] level b M N f ρ P Q) :
    Γ ⊢[PRAAx] le (pw (pw (pw M (places ρ f)*P) k) (num 4))
      (pw (pw (pw N k) f*pw Q k) (num 4)*pw b (num 30*(k*f))) := by
  unfold level at e
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (pw_le_pw (two*k) e)

theorem predecessor (b N k f : PTm n)
    (hb : Γ ⊢[PRAAx] le two b) (hn : Γ ⊢[PRAAx] le two N) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (pw (pw N k) f) (pw (pred (pw N k)) f*pw b f) := by
  have h : Γ ⊢[PRAAx] le two (pw N k) := le_trans hn (le_base_pw hk)
  have e := Common.pos_of_one_le (le_trans Common.one_le_two h)
  have step : Γ ⊢[PRAAx] le (pw N k) (pred (pw N k)*b) := by
    have q := le_congr (.eqRefl _) e h
    refine le_congr e.eqSymm (.eqRefl _) ?_
    ipra_le 𝔞 (pred (pw N k))*sl hb + sl q
  exact le_congr (.eqRefl _) (pw_mul_bases _ _ _) (pw_le_pw f step)

theorem unipotent_price (b M k f ρ : PTm n) (hm : Γ ⊢[PRAAx] le M (pw b (num 23))) :
    Γ ⊢[PRAAx] le (pw M (k*f)*unipotent M f ρ k)
      (pw (pw M (places ρ f)) k*pw b (num 23*(ρ*places ρ f))) := by
  unfold unipotent places
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (pw M ((two*ρ+one)*f*k)) (pw_le_pw (ρ*((two*ρ+one)*f)) hm))

theorem assemble (b w T Q J V F X s f : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hq : Γ ⊢[PRAAx] le one Q)
    (ht : Γ ⊢[PRAAx] le (T*Q) (J*X*pw b s))
    (hj : Γ ⊢[PRAAx] le (pw J (num 4)) (pw (V*Q) (num 4)*pw b (num 30*w)))
    (hv : Γ ⊢[PRAAx] le V (F*pw b f))
    (hs : Γ ⊢[PRAAx] le (num 4*(s+f)) w) :
    Γ ⊢[PRAAx] le (pw T (num 4)) (pw b (num 31*w)*pw (F*X) (num 4)) := by
  apply Common.mul_cancel_le (pw_one_le hq (num 4))
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw (num 4) ht)) ?_
  have u := le_trans hj
    (mul_le_mul_right _ (pw_le_pw (num 4) (mul_le_mul_right Q hv)))
  have v := mul_le_mul_right (pw (X*pw b s) (num 4)) u
  have exp : Γ ⊢[PRAAx] le (num 30*w+num 4*(s+f)) (num 31*w) := by ipra_le sl hs
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) v) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_right (pw (Q*F*X) (num 4)) (pw_le_pw_exp hb exp))

#print axioms fourth
#print axioms unipotent_price
#print axioms assemble

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio
