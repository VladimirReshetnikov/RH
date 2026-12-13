import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfGauge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSignedCongr

/-! Reading the twisted section at the negative real half-period
on the 2B mesh recovers the normalized origin value on the unit mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfTwisted

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans cross_data_congr)
open GaussianNameRingLaws (oneF)
open TerminalVacuumJacobiChartOverlap (jF jData cF cData)
open TerminalVacuumJacobiNameCoordinates (name_congr)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex)
open TerminalVacuumJacobiSigmaHalfGauge (phase_one chart_eq origin_one)
open TerminalVacuumJacobiSigmaName (twistedF twistedData)
open TerminalVacuumJacobiSummand (order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "o" => ZT.ofNat zero

def halfPoint (B : PTm n) : ZT n := -ZT.ofNat B

theorem normalized (N d z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent jF oneF (jData N d o o) z := by
  have base := TerminalVacuumJacobiNameScale.value N one d zero o o hN (le_refl _) hd
  have scale : Γ ⊢[PRAAx] crossEquivalent cF cF (cData N d zero o o) (cData one d zero o o) := by
    refine cross_data_congr _ _ _ _ _ _ ?_ (.eqRefl _) base
    exact congrPairT (congrPairT (congrPairT (Common.mul_one_right N) (.eqRefl d)) (mul_zero N))
      (congrPairT (congrPairT (mul_zero N) (mul_zero N)) (congrPairT (mul_zero N) (mul_zero N)))
  exact cross_trans _ _ _ _ _ _ (chart_eq N d hN hd) (cross_trans _ _ _ _ _ _ scale
    (cross_trans _ _ _ _ _ _ (cross_symm _ _ _ _ (chart_eq one d (le_refl _) hd)) (origin_one d z hd)))

theorem twisted_one (B d z : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent twistedF oneF (twistedData B d (halfPoint B) o) z := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have value := cross_trans _ _ _ _ _ _ (name_congr (two*B) d (halfAddress B (halfPoint B)) o o o hN hd
    (by ipra_lc [halfAddress,halfPoint]) (by ipra_lc)) (normalized _ d z hN hd)
  have phase := phase_one _ z (gaugeIndex (two*B) o) (order_positive _ hN) (by ipra_lc [gaugeIndex])
  ipra_name_ring with [phase,value] using [twistedF,twistedData,jF,jData]

#print axioms normalized
#print axioms twisted_one

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfTwisted
