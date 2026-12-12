import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkConditions

/-! Reserve a factor of 2^(7 f m²) for the local mass evaluations.
This includes replacing a power of the root discriminant divided
by 2π by a larger exponent even when that ratio is below one. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkReserve

open_ipra
open SpreadLinkConditions (tests masses)
open SpreadLinkFilling (sizes bessel)
open SpreadLinkRoot (weights)
open SpreadLinkRatio (lifts wide height envelope upper digits combined estimates dimensions)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def reserve (f m : PTm n) := pw two (num 7*f*m*m)

ipra_subst reserve

theorem binary (b k f m : PTm n) (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b)
    (hk : Γ ⊢[PRAAx] wide k m) (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] le (reserve f m*pw two (f*(k+m)+one)) (pw b (quo k (num 8)*f)) := by
  have q := Division.lt_mul_succ_quo (x := k) (Γ := Γ) (d := num 8) (c := num 7) (.eqRefl _)
  have h : Γ ⊢[PRAAx] le (num 7*m*m+k+m+one) (num 32*quo k (num 8)) := by
    unfold wide at hk
    have mm : Γ ⊢[PRAAx] le m (m*m) :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right m hm)
    ipra_le! with [hk,q,mm,hm]
  have e : Γ ⊢[PRAAx] le (num 7*f*m*m+(f*(k+m)+one)) (num 32*(quo k (num 8)*f)) := by
    ipra_le 𝔞 f*sl h+sl hf
  exact le_trans (le_congr (pw_add _ _ _) (pw_pow _ _ _).eqSymm (pw_le_pw_exp Common.one_le_two e))
    (pw_le_pw _ hb)

theorem shrink (b k f m X Y P Q : PTm n)
    (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b) (hk : Γ ⊢[PRAAx] wide k m)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f) (hq : Γ ⊢[PRAAx] le one Q)
    (cap : Γ ⊢[PRAAx] height b m f P Q)
    (e : Γ ⊢[PRAAx] envelope k f m (X*reserve f m) Y P Q) :
    Γ ⊢[PRAAx] upper b k f X Y P Q (digits k f m) := by
  unfold height at cap
  unfold envelope at e
  unfold upper digits
  apply Common.mul_cancel_le (pw_one_le hq m)
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) e) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (X*pw P k) (Common.mul_le_mul (pw_le_pw m cap) (binary b k f m hb hk hm hf)))

theorem allowance (b k f ρ X Y A B P Q J F : PTm n)
    (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b)
    (hk : Γ ⊢[PRAAx] wide k (lifts ρ))
    (hf : Γ ⊢[PRAAx] le one f)
    (e : Γ ⊢[PRAAx] estimates b k f ρ (X*reserve f (lifts ρ)) Y A B P Q J F) :
    Γ ⊢[PRAAx] le one (combined B Q ρ f) ⋏
      upper b k f X Y (combined A P ρ f) (combined B Q ρ f) (digits k f (lifts ρ)) := by
  unfold estimates at e
  ipra_rcases e as ⟨hb',hq,hj,hF,ha,hp,v,d⟩
  have size := Common.one_le_mul _ _ (pw_one_le hb' (lifts ρ)) (pw_one_le hq (SpreadLinkRatio.places ρ f))
  have h := SpreadLinkRatio.height_bound b f ρ A B P Q (le_trans (pw_one_le Common.one_le_two _) hb) ha hp
  exact .andI size (shrink _ _ _ _ _ _ _ _ hb hk (by unfold lifts; ipra_le!) hf size h
    (SpreadLinkRatio.cancel_factorials _ _ _ _ _ _ _ _ _ _ _ hj hF v d))

theorem scale (G d L b q r N k f ρ w u H P Q X Y J B C W : PTm n)
    (h : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (card : Γ ⊢[PRAAx] sizes G d L k N f B C X Y W)
    (mass : Γ ⊢[PRAAx] masses b k f ρ w u H P Q (X*reserve f (lifts ρ)) Y J) :
    Γ ⊢[PRAAx] dimensions G d L (bessel q r k f ρ B) b (q*r) N k f ρ B C X Y W := by
  have rg := h.andE₁
  have e := SpreadLinkFilling.guards _ _ _ _ _ _ _ rg
  have hb : Γ ⊢[PRAAx] le two b := by ipra_le! with [e.andE₁]
  have hk : Γ ⊢[PRAAx] le one k := by ipra_le! with [e.andE₂.andE₁]
  have wide' := rg.andE₂.andE₂.andE₁
  have t := rg.andE₂.andE₂.andE₂
  have paid := SpreadLinkConditions.paid _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h mass
  have bound := allowance _ _ _ _ _ _ _ _ _ _ _ _ rg.andE₁ wide' t.andE₁ paid
  unfold sizes at card
  ipra_rcases card as ⟨hw,hc,src,tgt⟩
  exact .andI hw (.andI hc (.andI (le_refl _) (.andI src (.andI tgt
    (SpreadLinkRatio.growth _ _ _ _ _ _ _ _ _ _ _ _ bound.andE₁ hk e.andE₂.andE₂.andE₂.andE₁
      t.andE₂.andE₁ h.andE₂.andE₁ bound.andE₂ (SpreadLinkRatio.paid _ _ _ _ hb wide'))))))

#print axioms scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkReserve
