import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLinkFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBesselLift

/-! The one-step mass inequality uses an upper cut of the root
discriminant and a lower cut of 2π. At every power up to a, the
two cuts together cost at most a factor four against the opposite
choices made for the final level. -/

set_option autoImplicit false
set_option maxHeartbeats 560000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassClocks

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open FinalLevelPiBracket (piDen piNum size_bounds later_grid_bounds precision precision_positive
  later_power_bounds)
open SpreadLinkRoot (root)
open SpreadLinkFactors (numerator denominator root_interval)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def top (D f W a : PTm n) := succ (root D f W)*FinalLevelPiBracket.denominator (precision a)

def bottom (W a : PTm n) := W*FinalLevelPiBracket.numerator (precision a)

def clocks (P Q U V a : PTm n) :=
  le one P ⋏ le one Q ⋏ le one V ⋏ le Q (num 16*P) ⋏
  le (V*P) (U*Q) ⋏ le (pw (U*Q) a) (num 4*pw (V*P) a)

ipra_subst clocks

private theorem pi_bound (p j : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (later : Γ ⊢[PRAAx] le p j) :
    Γ ⊢[PRAAx] le (two*piNum j) (num 16*piDen j) := by
  ipra_rcases size_bounds p hp as ⟨pos,_,hi⟩
  have cmp := (later_grid_bounds p j later).andE₂
  have den : Γ ⊢[PRAAx] le (piDen p) (FinalLevelPiBracket.denominator p) :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ (unit_positive p))
  apply Common.mul_cancel_le pos
  ipra_le sl cmp+(sl hi+8*sl den)*𝔞 (piDen j)

private theorem increment (r a : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (cost : Γ ⊢[PRAAx] le (two*a) r) :
    Γ ⊢[PRAAx] le (pw (succ r) a) (pw r a*two) :=
  le_congr (congrAp2 powF (.eqRefl _) (by ipra_ring)) (.eqRefl _)
    (SpreadBesselLift.lifted r one a hr (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) cost))

theorem measured (D f W b a j : PTm n) (hf : Γ ⊢[PRAAx] le one f)
    (hd : Γ ⊢[PRAAx] le one D) (cap : Γ ⊢[PRAAx] le D (pw b (two*f)))
    (hw : Γ ⊢[PRAAx] le one W) (cost : Γ ⊢[PRAAx] le (two*a) W)
    (later : Γ ⊢[PRAAx] le (precision a) j) :
    Γ ⊢[PRAAx] clocks (numerator D f W j) (denominator W j) (top D f W a) (bottom W a) a := by
  let r := root D f W
  let p := precision a
  have hp := precision_positive (Γ := Γ) a
  have wr := (root_interval D f W b hf hd cap).andE₁
  have atom := SpreadLinkFactors.ratio D f W b p j hf hd cap hw hp later
  have cut := size_bounds p hp
  have hn : Γ ⊢[PRAAx] le one (FinalLevelPiBracket.numerator p) :=
    le_trans (Common.one_le_mul _ _ Common.one_le_two cut.andE₁) cut.andE₂.andE₁
  refine .andI atom.andE₁ (.andI atom.andE₂.andE₁ (.andI (Common.one_le_mul _ _ hw hn)
    (.andI ?_ (.andI ?_ ?_))))
  · unfold denominator numerator
    exact le_congr (.eqRefl _) (by ipra_ring) (Common.mul_le_mul wr (pi_bound p j hp later))
  · unfold numerator denominator bottom top
    have h := Common.mul_le_mul (le_succ_self r) (later_grid_bounds p j later).andE₁
    exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left W h)
  · unfold numerator denominator bottom top
    have d := increment r a (le_trans hw wr) (le_trans cost wr)
    have h := Common.mul_le_mul d (later_power_bounds a j later).andE₂
    exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_left (pw W a) h)

theorem restrict (P Q U V a g : PTm n) (h : Γ ⊢[PRAAx] clocks P Q U V a)
    (hg : Γ ⊢[PRAAx] le g a) :
    Γ ⊢[PRAAx] le (pw (U*Q) g) (num 4*pw (V*P) g) := by
  unfold clocks at h
  ipra_rcases h as ⟨hp,_,hv,_,lo,hi⟩
  have e := eq_add_of_le hg
  apply Common.mul_cancel_le (pw_one_le (Common.one_le_mul V P hv hp) (monus a g))
  refine le_trans (mul_le_mul_right _ (pw_le_pw (monus a g) lo)) ?_
  exact le_congr (by ipra_pow_eq with [e]) (by ipra_pow_eq with [e]) hi

#print axioms measured
#print axioms restrict

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassClocks
