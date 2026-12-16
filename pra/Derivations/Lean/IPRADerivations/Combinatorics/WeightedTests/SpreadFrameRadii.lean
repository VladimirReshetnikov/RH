import IPRADerivations.Foundations.PowerTactics

/-! # Strict gaps between the frame radii and the squared residue moduli

One extra power of the base in each factor pays for the factor
eight and the place count, with room for a strict inequality. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.FrameColors

open_ipra

variable {q : ℕ} {Γ : List (Fm PTm q)}

def radius (b u f : PTm q) := two*f*(pw b u * pw b u)

ipra_subst radius

theorem gap (u v : PTm q) {b f : PTm q} (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le f b) (hu : Γ ⊢[PRAAx] lt u v) :
    Γ ⊢[PRAAx] lt (num 4*radius b u f) (pw b v * pw b v) := by
  have pos : Γ ⊢[PRAAx] le one b := le_trans (by ipra_le!) hb
  have room : Γ ⊢[PRAAx] lt (num 8*f) (b*b) := by
    ipra_le! with [hb,hf,mul_le_mul_right b hb]
  have step := pw_le_pw_exp pos (show Γ ⊢[PRAAx] le (succ u) v from hu)
  have h := pw_one_le pos u
  unfold radius
  exact lt_of_lt_of_le (lt_congr (by ipra_ring) (by ipra_pow_eq)
    (Order.mul_lt_mul_left (Common.one_le_mul _ _ h h) room)) (Common.mul_le_mul step step)

theorem product_gap {b f n : PTm q} (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] lt (num 4*radius b (num 134*n) f) (pw b (num 135*n) * pw b (num 135*n)) :=
  gap _ _ hb hf (by ipra_le! with [hn])

theorem shared_gap {b f n : PTm q} (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le f b) (hn : Γ ⊢[PRAAx] le one n) :
    Γ ⊢[PRAAx] lt (num 4*radius b (num 182*pw n two) f)
      (pw b (num 183*pw n two) * pw b (num 183*pw n two)) :=
  gap _ _ hb hf (by ipra_le! with [pw_one_le hn two])

theorem cell_bound {b f n i : PTm q} (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le n b) (hi : Γ ⊢[PRAAx] le i n) :
    Γ ⊢[PRAAx] lt i (pw b (two*f)) := by
  have pos : Γ ⊢[PRAAx] le one b := le_trans (by ipra_le!) hb
  have larger : Γ ⊢[PRAAx] lt b (b*b) := by ipra_le! with [hb,mul_le_mul_right b hb]
  exact lt_of_lt_of_le (lt_of_le_of_lt (le_trans hi hn) larger)
    (le_congr (Common.pw_two b) (.eqRefl _) (pw_le_pw_exp pos (by ipra_le! with [hf])))

#print axioms gap
#print axioms product_gap
#print axioms shared_gap
#print axioms cell_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.FrameColors
