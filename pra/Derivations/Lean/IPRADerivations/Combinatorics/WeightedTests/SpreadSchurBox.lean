import IPRADerivations.Foundations.PowerTactics

/-! # A cubic exponent budget for the frame box

The first factor costs at most 75 n² powers of b, the second 60 n².
The fourth power over i f entries therefore costs at most 540 n³ f. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 8800

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur

open_ipra

variable {a : ℕ} {Γ : List (Fm PTm a)} {b n N i l k : PTm a}

def box (b n N i l : PTm a) := pw (two*pw (pw b (num 37*n)) two) (i+one)*pw N l

ipra_subst box

theorem box_size (hb : Γ ⊢[PRAAx] le two b) (hn : Γ ⊢[PRAAx] le one n)
    (hi : Γ ⊢[PRAAx] le (i+one) n) (hl : Γ ⊢[PRAAx] le l n)
    (hN : Γ ⊢[PRAAx] le N (pw b (num 60*n))) :
    Γ ⊢[PRAAx] le (box b n N i l) (pw b (num 135*n*n)) := by
  have pos := le_trans Common.one_le_two hb
  have small := le_trans hb (le_congr (pw_one b) (.eqRefl _) (pw_le_pw_exp pos hn))
  have first : Γ ⊢[PRAAx] le (two*pw (pw b (num 37*n)) two) (pw b (num 75*n)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (mul_le_mul_right _ small)
  have left := le_trans (pw_le_pw (i+one) first) (pw_le_pw_exp (pw_one_le pos _) hi)
  have right := le_trans (pw_le_pw l hN) (pw_le_pw_exp (pw_one_le pos _) hl)
  exact le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul left right)

theorem box_bound (f : PTm a) (hb : Γ ⊢[PRAAx] le two b) (hn : Γ ⊢[PRAAx] le one n)
    (hi : Γ ⊢[PRAAx] le (i+one) n) (hl : Γ ⊢[PRAAx] le l n)
    (hN : Γ ⊢[PRAAx] le N (pw b (num 60*n)))
    (hk : Γ ⊢[PRAAx] le (num 540*pw n (num 3)) k) :
    Γ ⊢[PRAAx] le (pw (pw (box b n N i l) (i*f)) (num 4)) (pw b (k*f)) := by
  have pos := le_trans Common.one_le_two hb
  have col := mul_le_mul_right f (le_trans (le_add_right i one) hi)
  have cost := le_trans (pw_le_pw (i*f) (box_size hb hn hi hl hN))
    (pw_le_pw_exp (pw_one_le pos _) col)
  refine le_trans (pw_le_pw (num 4) cost) ?_
  have cube : Γ ⊢[PRAAx] pw n (num 3) ≐ n*n*n := by ipra_pow_eq
  ipra_rw [cube] at hk
  ipra_rw [pw_pow,pw_pow]
  exact pw_le_pw_exp pos (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_right f hk))

#print axioms box_bound

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Schur
