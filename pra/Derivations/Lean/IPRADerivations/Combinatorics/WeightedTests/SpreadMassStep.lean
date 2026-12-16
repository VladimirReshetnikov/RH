import IPRADerivations.Combinatorics.WeightedTests.SpreadMassComparison
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkReserve

/-! A per-rank inequality with the one-sided error two furnished
by a normalized density of at least one half. The upper cut U/V
bounds the root discriminant divided by 2π. The selected level uses
P/Q, which can be smaller. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassStep

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open SpreadMassClocks (clocks restrict)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def bound (X J U V g T : PTm n) := le (J*pw V g) (two*X*pw U g*T)

def step (M : PTm 2) (x U V f i : PTm n) :=
  bound (inst2 M i x) (inst2 M (succ i) x) U V (f*succ i) (pw (fact i) f)

def cost (f m : PTm n) := pw two (num 7*f*m)

ipra_subst bound
ipra_subst step [fact]
ipra_subst cost

theorem change (P Q U V a g X J T : PTm n)
    (clock : Γ ⊢[PRAAx] clocks P Q U V a) (hg : Γ ⊢[PRAAx] le g a)
    (h : Γ ⊢[PRAAx] bound X J U V g T) :
    Γ ⊢[PRAAx] le (J*pw Q g) (num 8*X*pw P g*T) := by
  have cmp := restrict P Q U V a g clock hg
  apply Common.mul_cancel_le (pw_one_le clock.andE₂.andE₂.andE₁ g)
  unfold bound at h
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_left (pw Q g) h)) ?_
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_left (two*X*T) cmp)

theorem payment (f m l : PTm n) (hf : Γ ⊢[PRAAx] le one f) (hm : Γ ⊢[PRAAx] le one m)
    (hl : Γ ⊢[PRAAx] le l (f*m)) :
    Γ ⊢[PRAAx] le (num 8*pw (num 16) l) (cost f m) := by
  have e : Γ ⊢[PRAAx] le (num 3+num 4*l) (num 7*f*m) := by
    ipra_le 3*sl (Common.one_le_mul _ _ hf hm)+4*sl hl
  exact le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw_exp Common.one_le_two e)

theorem uniform (P Q U V a g X J T f m : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hm : Γ ⊢[PRAAx] le one m)
    (clock : Γ ⊢[PRAAx] clocks P Q U V a) (hg : Γ ⊢[PRAAx] le g a)
    (gap : Γ ⊢[PRAAx] le a (g+f*m)) (h : Γ ⊢[PRAAx] bound X J U V g T) :
    Γ ⊢[PRAAx] le (J*pw Q a) (X*cost f m*pw P a*T) := by
  have e := eq_add_of_le hg
  have hl : Γ ⊢[PRAAx] le (monus a g) (f*m) := by ipra_le! with [e,gap]
  have tail := pw_le_pw (monus a g) clock.andE₂.andE₂.andE₂.andE₁
  have first := Common.mul_le_mul (change _ _ _ _ _ _ _ _ _ clock hg h) tail
  have last := mul_le_mul_left (X*pw P a*T) (payment f m _ hf hm hl)
  exact le_trans (le_congr (by ipra_pow_eq with [e]) (.eqRefl _) first)
    (le_congr (by ipra_pow_eq with [e]) (by ipra_pow_eq) last)

theorem column (M : PTm 2) (x P Q U V k m f i : PTm n)
    (hf : Γ ⊢[PRAAx] le one f) (hi : Γ ⊢[PRAAx] lt i m)
    (clock : Γ ⊢[PRAAx] clocks P Q U V (f*(k+m)))
    (h : Γ ⊢[PRAAx] step M x U V f (k+i)) :
    Γ ⊢[PRAAx] le (inst2 M (succ (k+i)) x * pw Q (f*(k+m)))
      (inst2 M (k+i) x * cost f m * pw P (f*(k+m)) * pw (fact (k+i)) f) := by
  exact uniform P Q U V (f*(k+m)) (f*succ (k+i)) _ _ _ f m hf
    (le_trans (Common.one_le_succ _) hi) clock (by ipra_le 𝔞 f*sl hi) (by ipra_le!) h

#print axioms column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassStep
