import IPRADerivations.Combinatorics.WeightedTests.SpreadProjectedCounts

/-! # Fitting the frame multiplicity and label range into the scale

Each preimage uses two frame choices. The fourth-power comparison
therefore charges eight copies of the single-frame exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 460000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers

open_ipra

variable {m : ℕ} {Γ : List (Fm PTm m)}
variable {n j f k b N M x y R : PTm m} {p label : PTm 2}

def frameExponent (n j f : PTm m) := num 2000 * pw n (num 6) * (j + one) * f

ipra_subst frameExponent

theorem frame_exponent_le (f : PTm m) (hn : Γ ⊢[PRAAx] le one n)
    (hk : Γ ⊢[PRAAx] le (num 32000 * pw n (num 9)) k)
    (hj : Γ ⊢[PRAAx] lt j (pw n (num 3) + one)) :
    Γ ⊢[PRAAx] le (num 8 * frameExponent n j f) (k * f) := by
  have width : Γ ⊢[PRAAx] le (j + one) (two * pw n (num 3)) := by
    ipra_le! with [hj,pw_one_le hn (num 3)]
  refine le_trans ?_ (mul_le_mul_right f hk)
  unfold frameExponent
  have combine : Γ ⊢[PRAAx] pw n (num 9) ≐ pw n (num 6) * pw n (num 3) := by ipra_pow_eq
  ipra_rw [combine]
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left (num 8 * num 2000 * pw n (num 6) * f) width)

theorem preimage_of_frames (hn : Γ ⊢[PRAAx] le one n)
    (hk : Γ ⊢[PRAAx] le (num 32000 * pw n (num 9)) k) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j (pw n (num 3) + one))
    (mult : Γ ⊢[PRAAx] multiplicity p label N M x y j
      (R * (pw b (frameExponent n j f) * pw b (frameExponent n j f)))) :
    Γ ⊢[PRAAx] preimageBound p label N M x y j R (pw b (k * f)) := by
  have loss := pw_le_pw_exp hb (frame_exponent_le f hn hk hj)
  refine .exI (pw b (frameExponent n j f)) ?_
  simp only [Fm.subst_and,subst_multiplicity,PTm.subst_mul,subst_le,pw,subst_ap2,PTm.subst_num,
    Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  exact .andI mult (le_congr (by ipra_pow_eq) (.eqRefl _) loss)

theorem label_count (hn : Γ ⊢[PRAAx] le one n)
    (hk : Γ ⊢[PRAAx] le (num 32000 * pw n (num 9)) k) (hb : Γ ⊢[PRAAx] le two b)
    (hf : Γ ⊢[PRAAx] le one f) (hnb : Γ ⊢[PRAAx] le n b) :
    Γ ⊢[PRAAx] le (pw (pw n (num 3) + one) (num 4)) (pw b (k * f)) := by
  have width : Γ ⊢[PRAAx] le (pw n (num 3) + one) (two * pw n (num 3)) := by
    ipra_le! with [pw_one_le hn (num 3)]
  have base := le_trans width (Common.mul_le_mul hb (pw_le_pw (num 3) hnb))
  have lower : Γ ⊢[PRAAx] le (num 16) (k * f) := by
    ipra_le! with [hk,pw_one_le hn (num 9),hf]
  exact le_trans (pw_le_pw (num 4) base)
    (le_congr (by ipra_pow_eq) (.eqRefl _) (pw_le_pw_exp (le_trans Common.one_le_two hb) lower))

#print axioms frame_exponent_le
#print axioms preimage_of_frames
#print axioms label_count

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers
