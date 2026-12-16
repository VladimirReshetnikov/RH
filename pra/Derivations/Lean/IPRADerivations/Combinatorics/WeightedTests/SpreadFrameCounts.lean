import IPRADerivations.Combinatorics.WeightedTests.SpreadFrameBound

/-! # Compare a frame product with the main moment

Only the forward cardinality bounds enter. The extra factor 2^f
pays for replacing each predecessor by the full level power. -/

set_option autoImplicit false
set_option maxHeartbeats 640000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (source predecessor)
open SpreadNeighborRankWeights.Program (cardinalities numerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {G d L B C N k f ρ W X J A Z R b w H u : PTm n}

private theorem count_transfer {S Y V E : PTm n} (hw : Γ ⊢[PRAAx] le one W)
    (src : Γ ⊢[PRAAx] le (B*(V*C*X)) (d*W))
    (tgt : Γ ⊢[PRAAx] le (L*(W*S)) (G*(J*Y)))
    (h : Γ ⊢[PRAAx] le (J*A) (X*Z*R))
    (e : Γ ⊢[PRAAx] le E (V*pw two f)) :
    Γ ⊢[PRAAx] le (L*(B*d*(E*C*(A*S)))) (pw two f*R*(Z*Y*(G*(d*d)))) := by
  apply Common.mul_cancel_le hw
  refine le_trans (le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_right (B*d*C*A) (Common.mul_le_mul tgt e))) ?_
  refine le_trans (le_congr (by ipra_ring) (.eqRefl _)
    (mul_le_mul_left (B*d*C*G*Y*V*pw two f) h)) ?_
  exact le_congr (by ipra_ring) (by ipra_ring)
    (mul_le_mul_left (d*G*Y*pw two f*Z*R) src)

theorem compare_counts (hw : Γ ⊢[PRAAx] le one W) (hn : Γ ⊢[PRAAx] le two N)
    (hk : Γ ⊢[PRAAx] le one k)
    (card : Γ ⊢[PRAAx] cardinalities G d L k N f ρ B C X (numerator b w H u k f ρ J) W)
    (h : Γ ⊢[PRAAx] le (J*A) (X*Z*R)) :
    Γ ⊢[PRAAx] le (L*frameCost (B*d) N k f ρ C A)
      (pw two f*R*(numerator b w H u k f ρ Z*(G*(d*d)))) := by
  unfold cardinalities numerator source at card
  exact count_transfer hw card.andE₂.andE₁ card.andE₂.andE₂ h
    (predecessor two N k f (le_refl _) hn hk)

#print axioms compare_counts

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
