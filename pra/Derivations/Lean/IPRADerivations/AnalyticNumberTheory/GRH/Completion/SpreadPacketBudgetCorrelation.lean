import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketBudgetProfile

/-! Build an explicit link certificate from rational packet correlations. Only the deviation of the original packet is required at the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget

open_ipra
open LeanProofs.IPRA.Analysis
open SpreadTranslatedArray (coordinates cost funded all_blocks)
open SpreadGreedyStack (target)
open SpreadProjectedOrbit (price)
open SpreadLinkYoung (deviation_test)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem of_correlations (S : PTm 3) (p f : PTm 2) (G M d y x T b v : PTm n)
    (hg : Γ ⊢[PRAAx] succ (fstT y) ≐ G) (hy : Γ ⊢[PRAAx] target y ≐ M)
    (hw : Γ ⊢[PRAAx] fstT (sndT y) ≐ d)
    (hd : Γ ⊢[PRAAx] le one d) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (ht : Γ ⊢[PRAAx] le one T)
    (room : Γ ⊢[PRAAx] le (two*pw b (num 4)*v) (G*d))
    (mass : Γ ⊢[PRAAx] le (ap2 (sumF f) G x) (T*G))
    (dev : Γ ⊢[PRAAx] deviation_test S M d y b)
    (a : Γ ⊢[PRAAx] off S f G M d y x T b v) :
    Γ ⊢[PRAAx] price (links S b) S p G M d y b v :=
  of_budget S p G M d y b v (by ipra_le! with [hb])
    (profiled (coordinates S) S f G M d y (cost S G M d y) x T b v
      (.andI hg (.andI hy (.andI hw (.andI (funded S G M d y) (all_blocks S G M d y hg hy hw zero)))))
      hd hb ht room mass dev a)

#print axioms of_correlations

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadPacketBudget
