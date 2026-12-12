import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkLevel

/-! Combine the level lower bound with an upper bound for mass
times degree. The two estimates use the same rational height P/Q,
so its k-th power cancels. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def upper (b k f X Y P Q t : PTm n) :=
  le (Y*pw (fact (pred k)) f*pw Q k) (X*pw P k*pw b t)

def allowance (b k f ρ t : PTm n) :=
  le (num 4*(num 23*(ρ*places ρ f)+t+f)) (k*f) ⋏ le two b

ipra_subst upper [fact]
ipra_subst allowance

theorem price (b M k f ρ C X Y P Q t : PTm n)
    (hm : Γ ⊢[PRAAx] le M (pw b (num 23))) (e : Γ ⊢[PRAAx] upper b k f X Y P Q t) :
    Γ ⊢[PRAAx] le ((pw M (k*f)*scale k f C*(unipotent M f ρ k*Y))*pw Q k)
      (pw (pw M (places ρ f)*P) k*(C*X)*pw b (num 23*(ρ*places ρ f)+t)) := by
  unfold upper at e
  unfold scale
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_right C (Common.mul_le_mul (unipotent_price b M k f ρ hm) e))

theorem growth (b M N k f ρ C X Y P Q t : PTm n)
    (hq : Γ ⊢[PRAAx] le one Q) (hk : Γ ⊢[PRAAx] le one k)
    (hm : Γ ⊢[PRAAx] le M (pw b (num 23))) (hn : Γ ⊢[PRAAx] le two N)
    (low : Γ ⊢[PRAAx] level b M N f ρ P Q)
    (high : Γ ⊢[PRAAx] upper b k f X Y P Q t)
    (paid : Γ ⊢[PRAAx] allowance b k f ρ t) :
    Γ ⊢[PRAAx] comparison b M (k*f) (source N k f C X) (unipotent M f ρ k*Y) (scale k f C) := by
  have a := price b M k f ρ C X Y P Q t hm high
  have c := assemble _ _ _ _ _ _ _ _ _ _ (le_trans Common.one_le_two paid.andE₂)
    (pw_one_le hq k) a (fourth _ _ _ _ _ _ _ _ low) (predecessor b N k f paid.andE₂ hn hk) paid.andE₁
  unfold comparison source
  exact le_congr (.eqRefl _) (by ipra_pow_eq) c

#print axioms growth

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio
