import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborAtlas

/-! The chart search bound also covers noncanonical record codes.
The pairing has gaps, so a projection argument must use an
inequality rather than assuming a decode-encode identity. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLiveBound

open_ipra
open SpreadNeighborAtlas

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem repack (z : PTm n) :
    Γ ⊢[PRAAx] le z (pairT (fstT z) (sndT z)) := by
  have r : Γ ⊢[PRAAx] le (isqrt z) (fstT z+sndT z) := by
    have e := monus_max (Γ := Γ) (isqrt z) (fstT z)
    exact le_congr (.eqRefl _) (e.eqSymm.eqTrans (add_comm _ _)) (le_add_left _ _)
  have a : Γ ⊢[PRAAx] z ≐ isqrt z * isqrt z + fstT z := eq_add_of_le (isqrt_le z)
  unfold pairT
  refine le_congr a.eqSymm (.eqRefl _) ?_
  ipra_le 𝔞 (isqrt z+fstT z+sndT z)*sl r

theorem bounded (A : Atlas) (d x : PTm n) (h : Γ ⊢[PRAAx] live A d x) :
    Γ ⊢[PRAAx] lt d (bound A x) := by
  ipra_obtain ⟨ht,hp,hs,hr⟩ := h
  have pm := le_trans (le_of_lt hp) (sum_term_le A.marks ht)
  have rr := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (orientation d) hs))
    (le_of_lt hr)
  exact Common.succ_le_succ (le_trans (repack d)
    (pairT_mono (le_of_lt ht) (le_trans (repack _) (pairT_mono pm rr))))

#print axioms bounded

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborLiveBound
