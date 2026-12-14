import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingUniformDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayLinearGuardCommon

/-! The same adaptive lift covers the common column order and the
degree bound for the loss in the scaled polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open ReplayLinear (commonOrder)
open TerminalFillingTraceLabelCounts (degreeCounts)
open TerminalFillingKronecker (totalDegree)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem grid_double_width (J : PTm n) : Γ ⊢[PRAAx] le (J + J) (pw (succ J) J) := by
  ipra_cases (zero_or_succ J) as [hz,hs]
  · ipra_rw [hz,zero_add]
    exact zero_le _
  have low := pw_one_le (Common.one_le_of_pos hs) (pred J)
  refine le_congr (congrAdd (.eqRefl _) hs.eqSymm) (congrAp2 powF hs.eqSymm (.eqRefl _)) ?_
  refine le_trans ?_ (GaussianDescentClockArithmetic.bernoulli J (pred J))
  exact le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ low)

theorem common_order_degree {Δ : List (Fm PTm 1)} (p d U N i J H P : PTm 1) (T : PTm 2)
    (hp : Δ ⊢[PRAAx] prime p)
    (degree : Δ ⊢[PRAAx] totalDegree (degreeCounts (succ d) i N) N ≐ d)
    (wide : Δ ⊢[PRAAx] lt (pw (succ d) U * d * N) J)
    (enough : Δ ⊢[PRAAx] le (H + VectorGrid.depth (succ H + guardDigits p T J) J zero) P) :
    Δ ⊢[PRAAx] le (commonOrder p d J T + d) P := by
  have hd := degree_le_width d N U i J degree wide
  have dbl := le_trans (Common.add_le_add hd hd) (grid_double_width J)
  have fee := le_congr (TerminalJetExponential.divisor_value p d hp) (.eqRefl _)
    (divisor_cost_double p d hp)
  unfold commonOrder
  unfold TerminalJetExponential.factorialCost at fee
  refine le_trans ?_ (le_trans (guard_room _ _ _) enough)
  exact le_congr (by ipra_ring) (.eqRefl _) (add_le_add_left _ (le_trans fee dbl))

#print axioms grid_double_width
#print axioms common_order_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
