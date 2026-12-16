import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborWidth
import IPRADerivations.Combinatorics.WeightedTests.SpreadLinkRescale

/-! A nonempty class list supplies a positive total mass. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborDenominator (at_class common_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem class_exists {A : Program} {x : PTm n} (h : Γ ⊢[PRAAx] A.level x)
    (a : Γ ⊢[PRAAx] le one (inst1 A.counts x)) :
    Γ ⊢[PRAAx] le one (inst1 A.install.counts x) := by
  change Γ ⊢[PRAAx] le one (inst1 A.compact.counts x)
  rw [count_at]
  exact le_trans (Common.one_le_succ _) (represented (t := zero) h a).andE₁

theorem total_positive {A : Program} {x i : PTm n} (h : Γ ⊢[PRAAx] A.frames x)
    (hi : Γ ⊢[PRAAx] lt i (inst1 A.height x))
    (a : Γ ⊢[PRAAx] le one (inst1 A.counts (pairT i x))) :
    Γ ⊢[PRAAx] le one (inst2 A.install.total i x) := by
  have b : Γ ⊢[PRAAx] A.level (pairT i x) := by
    ipra_elim h at i with [hi] using [subst_level]
  have c : Γ ⊢[PRAAx] A.install.frames x := compact_frames h
  have t : Γ ⊢[PRAAx] lt zero (inst1 A.install.counts (pairT i x)) := class_exists b a
  have e := (at_class (paid c hi) t).andE₂
  have z := common_positive (valid_of_frames c)
  rw [total_at]
  exact le_trans (OrderTactics.one_le_of_mul_left (le_congr (.eqRefl _) e.eqSymm z)) (term_le_sum _ t)

#print axioms total_positive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
