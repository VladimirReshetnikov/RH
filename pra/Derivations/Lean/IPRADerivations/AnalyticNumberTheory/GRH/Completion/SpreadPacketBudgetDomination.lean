import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetReserve
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetPeak

/-! Prove the whole link price from just the original Gram deviation at unit scale, a width inequality and the action. Positivity controls every nonidentity coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadGramEntries (Coordinates)
open SpreadGreedyStack (target)
open SpreadTranslatedArray (coordinates cost funded all_blocks)
open SpreadTranslatedUnitary (recorded action)
open SpreadTranslatedMoment (fourth)
open SpreadPositiveWeight (coefficient coefficient_read)
open SpreadLinkYoung (clear)
open SpreadProjectedOrbit (price)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sharp_weight (C : Coordinates) (S : PTm 3) (G M d y R b : PTm n)
    (rows : Γ ⊢[PRAAx] recorded C S G M d y R) (hd : Γ ⊢[PRAAx] le one d)
    (e : Γ ⊢[PRAAx] unitTest S M d y b) :
    Γ ⊢[PRAAx] le (inst2 (coefficient C) zero y) (cap b*d*fourth R) := by
  unfold recorded at rows
  ipra_rcases rows as ⟨hg,hm,hw,hr,panel⟩
  have h0 : Γ ⊢[PRAAx] lt zero G := le_congr (.eqRefl _) hg (Common.one_le_succ _)
  have sq := Common.one_le_mul _ _ hr hr
  exact clear _ _ _ _ (Common.one_le_mul _ _ sq sq)
    (coefficient_read C S G M d y R zero hg hm hw hr panel hd h0)
    (fourth_moment S M d y b hd e)

theorem of_domination (S : PTm 3) (p inv U : PTm 2) (G M d y b v : PTm n)
    (hg : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hy : Γ ⊢[PRAAx] target y ≐ M)
    (hw : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
    (a : Γ ⊢[PRAAx] action S p inv U G M d y)
    (hm : Γ ⊢[PRAAx] le one M) (hd : Γ ⊢[PRAAx] le one d)
    (hb : Γ ⊢[PRAAx] le (num 9) b) (w : Γ ⊢[PRAAx] room v d b)
    (e : Γ ⊢[PRAAx] unitTest S M d y b) :
    Γ ⊢[PRAAx] price (links S b) S p G M d y b v := by
  have rows : Γ ⊢[PRAAx] recorded (coordinates S) S G M d y (cost S G M d y) :=
    .andI hg (.andI hy (.andI hw (.andI (funded S G M d y) (all_blocks S G M d y hg hy hw zero))))
  exact of_budget S p G M d y b v (by ipra_le! with [hb])
    (absorb_peak _ _ _ _ _ _ w
      (le_trans (peak _ _ _ _ _ _ _ _ _ _ rows a hm hd)
        (mul_le_mul_left G (sharp_weight _ _ _ _ _ _ _ _ rows hd e))))

#print axioms sharp_weight
#print axioms of_domination

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
