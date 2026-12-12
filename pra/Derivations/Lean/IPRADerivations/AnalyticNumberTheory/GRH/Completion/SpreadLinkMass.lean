import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkExponent

/-! Separate the mass ratio from the degree estimate. F stands for
the common product of factorials in ranks k through r−1. It cancels,
leaving the extra factorial (k−1)! in the moment comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 450000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A/B bounds the product of all weights and P/Q estimates the
root discriminant divided by 2π. Both are used in the level test. -/
def combined (A P ρ f : PTm n) := pw A (lifts ρ)*pw P (places ρ f)

def volume (P Q k f ρ X J F : PTm n) :=
  let a := places ρ f*(k+lifts ρ)
  le (J*pw Q a) (two*X*pw P a*pw F f)

def degree (A B k f ρ Y J F : PTm n) :=
  let a := lifts ρ*(k+lifts ρ)
  le (Y*pw (fact (pred k)) f*pw F f*pw B a)
    (J*pw A a*pw two (f*(k+lifts ρ)))

def estimates (b k f ρ X Y A B P Q J F : PTm n) :=
  le one B ⋏ le one Q ⋏ le one J ⋏ le one F ⋏ le A (pw b f*B) ⋏ le P (b*Q) ⋏
  volume P Q k f ρ X J F ⋏ degree A B k f ρ Y J F

ipra_subst combined
ipra_subst volume
ipra_subst degree [fact]
ipra_subst estimates

theorem height_bound (b f ρ A B P Q : PTm n)
    (hb : Γ ⊢[PRAAx] le one b)
    (ha : Γ ⊢[PRAAx] le A (pw b f*B)) (hp : Γ ⊢[PRAAx] le P (b*Q)) :
    Γ ⊢[PRAAx] height b (lifts ρ) f (combined A P ρ f) (combined B Q ρ f) := by
  have e : Γ ⊢[PRAAx] le (f*lifts ρ+places ρ f) (two*lifts ρ*f) := by
    unfold lifts places
    ipra_le 𝔞 f
  unfold height combined
  refine le_trans (Common.mul_le_mul (pw_le_pw _ ha) (pw_le_pw _ hp)) ?_
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_right _ (pw_le_pw_exp hb e))

theorem cancel_factorials (k f ρ X Y A B P Q J F : PTm n)
    (hj : Γ ⊢[PRAAx] le one J) (hf : Γ ⊢[PRAAx] le one F)
    (v : Γ ⊢[PRAAx] volume P Q k f ρ X J F) (d : Γ ⊢[PRAAx] degree A B k f ρ Y J F) :
    Γ ⊢[PRAAx] envelope k f (lifts ρ) X Y (combined A P ρ f) (combined B Q ρ f) := by
  dsimp only [volume] at v
  dsimp only [degree] at d
  unfold envelope combined
  apply Common.mul_cancel_le (Common.one_le_mul _ _ hj (pw_one_le hf f))
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (Common.mul_le_mul v d)

theorem allowance_of_estimates (b k f ρ X Y A B P Q J F : PTm n)
    (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b)
    (hk : Γ ⊢[PRAAx] wide k (lifts ρ))
    (hf : Γ ⊢[PRAAx] le one f)
    (e : Γ ⊢[PRAAx] estimates b k f ρ X Y A B P Q J F) :
    Γ ⊢[PRAAx] le one (combined B Q ρ f) ⋏
      upper b k f X Y (combined A P ρ f) (combined B Q ρ f) (digits k f (lifts ρ)) := by
  unfold estimates at e
  ipra_rcases e as ⟨hb',hq,hj,hF,ha,hp,v,d⟩
  have size := Common.one_le_mul _ _ (pw_one_le hb' (lifts ρ)) (pw_one_le hq (places ρ f))
  have h := height_bound b f ρ A B P Q (le_trans (pw_one_le Common.one_le_two _) hb) ha hp
  exact .andI size (shrink _ _ _ _ _ _ _ _ hb hk (by unfold lifts; ipra_le!) hf size h
    (cancel_factorials _ _ _ _ _ _ _ _ _ _ _ hj hF v d))

#print axioms allowance_of_estimates

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio
