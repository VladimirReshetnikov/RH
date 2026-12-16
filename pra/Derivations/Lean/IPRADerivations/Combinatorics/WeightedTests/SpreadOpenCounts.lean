import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenWeights
import IPRADerivations.Combinatorics.WeightedTests.SpreadOpenBudgets

/-! # The level and class factors in the open-cell estimate

Each class has C coordinates. The pair bound counts classes, while the
matrix dimension m counts all their coordinates. One unipotent factor
pays for the labels and a second pays for the level of the cell. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadLinkRatio (unipotent lifts)
open SpreadNeighborRankWeights.Program (factorials numerator)
open SpreadBesselDegree (product)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {M f ρ k j P B m C d : PTm n}

theorem level_le_unipotent (f k : PTm n)
    (hm : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] le j ρ) :
    Γ ⊢[PRAAx] le (levelPower M j f k) (unipotent M f ρ k) := by
  refine pw_le_pw_exp hm ?_
  ipra_le 𝔞 f * 𝔞 ρ * (2 * 𝔞 ρ + 1) + 2 * 𝔞 k * 𝔞 f * sl hj

theorem pair_count {T D : PTm n}
    (ht : Γ ⊢[PRAAx] le T (B*unipotent M f ρ k))
    (hd : Γ ⊢[PRAAx] le (D*C) m) :
    Γ ⊢[PRAAx] le (T*D*C) (B*unipotent M f ρ k*m) :=
  le_congr (mul_assoc _ _ _).eqSymm (.eqRefl _) (Common.mul_le_mul ht hd)

theorem open_counts
    (hm : Γ ⊢[PRAAx] le one M) (hj : Γ ⊢[PRAAx] le j ρ)
    (hd : Γ ⊢[PRAAx] le d C)
    (hp : Γ ⊢[PRAAx] le (P*C) (B*unipotent M f ρ k*m)) :
    Γ ⊢[PRAAx] le (pw d two*P*levelPower M j f k) (C*(B*m)*pw (unipotent M f ρ k) two) := by
  have h := Common.mul_le_mul (Common.mul_le_mul hd (mul_le_mul_left P hd))
    (level_le_unipotent f k hm hj)
  refine le_trans (le_congr (by ipra_pow_eq) (.eqRefl _) h) ?_
  exact le_congr (.eqRefl _) (by ipra_pow_eq)
    (mul_le_mul_right (unipotent M f ρ k) (mul_le_mul_left C hp))

#print axioms pair_count
#print axioms open_counts

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
