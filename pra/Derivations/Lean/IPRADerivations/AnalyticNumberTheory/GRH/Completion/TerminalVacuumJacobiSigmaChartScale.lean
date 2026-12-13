import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaScalarUnique
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNameScale

/-! The chart at the shifted point commutes with subdivision of
the underlying grid. Both its half period and its height are measured
in units of that grid. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaChartScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianNameEquivalence (crossEquivalent cross_data_congr)
open TerminalVacuumJacobiChartOverlap (cF cData)
open TerminalVacuumJacobiCoordinateScale (scaled)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open GaussianNameRingLaws (zeroF)
open GaussianNameEquivalence (cross_trans)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem shifted_scale (m B d H : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent cF cF
      (cData (two*(m*B)) d (m*H) (halfAddress (m*B) (scaled m a)) (scaled m b))
      (cData (two*B) d H (halfAddress B a) b) := by
  have h := TerminalVacuumJacobiNameScale.value m (two*B) d H (halfAddress B a) b hm
    (Common.one_le_mul _ _ Common.one_le_two hB) hd
  refine cross_data_congr _ _ _ _ _ _ ?_ (.eqRefl _) h
  have pos : Γ ⊢[PRAAx] m*(a.pos+B) ≐ m*a.pos+m*B := by ipra_ring
  have neg : Γ ⊢[PRAAx] m*(a.neg+zero) ≐ m*a.neg+zero := by ipra_ring
  exact congrPairT (congrPairT (congrPairT (by ipra_ring) (.eqRefl d)) (.eqRefl _))
    (congrPairT (congrPairT pos neg) (.eqRefl _))

local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one

theorem shifted_zero (m d H z : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent cF zeroF (cData (two*m) d (m*H) (halfAddress m Z0) Z0) z := by
  have base := cross_trans _ _ _ _ _ _
    (TerminalVacuumJacobiNameScale.value m two d H Z1 Z0 hm Common.one_le_two hd)
    (TerminalVacuumJacobiSigmaChartZero.chart_zero d H z hd)
  refine cross_data_congr _ _ _ _ _ _ ?_ (.eqRefl _) base
  have pos : Γ ⊢[PRAAx] m*one ≐ zero+m := by ipra_ring
  have neg : Γ ⊢[PRAAx] m*zero ≐ zero+zero := by ipra_ring
  exact congrPairT (congrPairT (congrPairT (mul_comm m two) (.eqRefl d)) (.eqRefl _))
    (congrPairT (congrPairT pos neg) (congrPairT (mul_zero m) (mul_zero m)))

#print axioms shifted_scale
#print axioms shifted_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaChartScale
