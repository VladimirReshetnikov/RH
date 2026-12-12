import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkGrowth

/-! The volume and degree estimates use the larger exponent k+m
where m = 2ρ+2. Pay the surplus m powers and an independent
factor 2^(f(k+m)+1) before the fourth-power comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lifts (ρ : PTm n) := two*ρ+two

def digits (k f m : PTm n) := (quo k (num 8)+two*m*m)*f

def wide (k m : PTm n) := le (num 256*m*m) k

def height (b m f P Q : PTm n) := le P (pw b (two*m*f)*Q)

def envelope (k f m X Y P Q : PTm n) :=
  le (Y*pw (fact (pred k)) f*pw Q (k+m)) (X*pw P (k+m)*pw two (f*(k+m)+one))

ipra_subst lifts
ipra_subst digits
ipra_subst wide
ipra_subst height
ipra_subst envelope [fact]

theorem paid (b k f ρ : PTm n) (hb : Γ ⊢[PRAAx] le two b)
    (hk : Γ ⊢[PRAAx] wide k (lifts ρ)) :
    Γ ⊢[PRAAx] allowance b k f ρ (digits k f (lifts ρ)) := by
  have q := Division.mul_quo_le (x := k) (Γ := Γ) (d := num 8) (c := num 7) (.eqRefl _)
  have e : Γ ⊢[PRAAx] le (num 4*(num 23*(ρ*(two*ρ+one)) +
      (quo k (num 8)+two*lifts ρ*lifts ρ) + one)) k := by
    apply Common.mul_cancel_le Common.one_le_two
    unfold wide lifts at hk
    unfold lifts
    ipra_le! with [hk,q]
  unfold digits
  refine .andI ?_ hb
  unfold places
  exact le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right f e)

theorem binary (b k f m : PTm n) (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b)
    (hk : Γ ⊢[PRAAx] wide k m) (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f) :
    Γ ⊢[PRAAx] le (pw two (f*(k+m)+one)) (pw b (quo k (num 8)*f)) := by
  have q := Division.lt_mul_succ_quo (x := k) (Γ := Γ) (d := num 8) (c := num 7) (.eqRefl _)
  have h : Γ ⊢[PRAAx] le (k+m+one) (num 32*quo k (num 8)) := by
    unfold wide at hk
    have mm : Γ ⊢[PRAAx] le m (m*m) :=
      le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right m hm)
    ipra_le! with [hk,q,mm,hm]
  have e : Γ ⊢[PRAAx] le (f*(k+m)+one) (num 32*(quo k (num 8)*f)) := by
    ipra_le 𝔞 f*sl h+sl hf
  exact le_trans (le_congr (.eqRefl _) (pw_pow _ _ _).eqSymm (pw_le_pw_exp Common.one_le_two e))
    (pw_le_pw _ hb)

theorem shrink (b k f m X Y P Q : PTm n)
    (hb : Γ ⊢[PRAAx] le (pw two (num 32)) b) (hk : Γ ⊢[PRAAx] wide k m)
    (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] le one f) (hq : Γ ⊢[PRAAx] le one Q)
    (cap : Γ ⊢[PRAAx] height b m f P Q)
    (e : Γ ⊢[PRAAx] envelope k f m X Y P Q) :
    Γ ⊢[PRAAx] upper b k f X Y P Q (digits k f m) := by
  unfold height at cap
  unfold envelope at e
  unfold upper digits
  apply Common.mul_cancel_le (pw_one_le hq m)
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) e) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq)
    (mul_le_mul_left (X*pw P k) (Common.mul_le_mul (pw_le_pw m cap) (binary b k f m hb hk hm hf)))

#print axioms paid
#print axioms shrink

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadLinkRatio
