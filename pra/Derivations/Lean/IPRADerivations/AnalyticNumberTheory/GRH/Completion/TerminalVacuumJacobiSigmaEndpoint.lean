import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaShiftChart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaUniformSlope

/-! Represent the exact numerator of the refined divided difference
at the scaled half-period using the original sigma coordinates.
Both the horizontal offset and the order of the denominator are
accounted for on the literal data codes. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaEndpoint

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent cross_trans)
open GaussianNameReciprocal (name_fast product_one)
open TerminalVacuumJacobiChartOverlap (gF gData jF jData tF tData cF cData)
open TerminalVacuumJacobiHermitianSection (factorData factorHeight factor_name factor_apart)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress gaugeIndex)
open TerminalVacuumJacobiSigmaName (twistedF twistedData candidateF candidateData candidate_name twisted_name)
open TerminalVacuumJacobiSigmaShiftGauge (twist shifted_gauge)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open GaussianNameRingLaws (zeroF)
open TerminalVacuumJacobiCoordinateScale (scaled)
open TerminalVacuumJacobiQuotientName (differenceF differenceData)
open TerminalVacuumJacobiSigmaChartZero (chart_zero)
open TerminalVacuumJacobiSigmaShiftChart (shifted_chart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one

def numerator (m d H : PTm n) (u v : ZT n) :=
  differenceData (m*two) d (m*H) (scaled m Z1) (scaled m Z0) u v

theorem shifted_data (m d J : PTm n) (u v : ZT n) :
    Γ ⊢[PRAAx] cData (m*two) d J (scaled m Z1+u) (scaled m Z0+v) ≐
      cData (two*m) d J (halfAddress m u) v := by
  change Γ ⊢[PRAAx] cData (m*two) d J ⟨m*one+u.pos,m*zero+u.neg⟩ ⟨m*zero+v.pos,m*zero+v.neg⟩ ≐
    cData (two*m) d J ⟨u.pos+m,u.neg+zero⟩ ⟨v.pos,v.neg⟩
  ipra_congr (cData (var 0) (var 1) (var 2) ⟨var 3,var 4⟩ ⟨var 5,var 6⟩ : PTm 7)
    with [mul_comm m two,.eqRefl d,.eqRefl J,(by ipra_ring),(by ipra_ring),(by ipra_ring),(by ipra_ring)]
    using [cData,TerminalVacuumJacobiGaugeValueName.subst_data,ZT.subst]

theorem shifted_difference (m d H : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent differenceF cF (numerator m d H u v)
      (cData (two*m) d (m*H) (halfAddress m u) v) := by
  have base := cross_trans _ _ _ _ _ _
    (TerminalVacuumJacobiNameScale.value m two d H Z1 Z0 hm Common.one_le_two hd)
    (chart_zero d H zero hd)
  have endPoint := shifted_data (Γ := Γ) m d (m*H) u v
  have hN := Common.one_le_mul _ _ hm Common.one_le_two
  have origin := TerminalVacuumJacobiGaugeValueName.point_name (m*two) d (m*H)
    (scaled m Z1) (scaled m Z0) hN hd
  have dest := TerminalVacuumJacobiGaugeValueName.point_name (m*two) d (m*H)
    (scaled m Z1+u) (scaled m Z0+v) hN hd
  have target := TerminalVacuumJacobiGaugeValueName.point_name (two*m) d (m*H)
    (halfAddress m u) v (Common.one_le_mul _ _ Common.one_le_two hm) hd
  have read := GaussianNameEquivalence.cross_data_congr cF cF _ _ _ _ (.eqRefl _) endPoint
    (GaussianNameEquivalence.cross_refl _ _ dest)
  ipra_name_ring with [origin,dest,target,base,read] using [numerator,differenceF,differenceData,
    cF,cData,TerminalVacuumJacobiSigmaChartZero.chartF]

theorem sigma_numerator (m d H : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent differenceF (multiplyF gF twistedF)
      (numerator m d H u v)
      (multiplyData gF twistedF (gData (two*m) d (m*H) u v) (twistedData m d u v)) :=
  cross_trans _ _ _ _ _ _ (shifted_difference m d H u v hm hd)
    (GaussianNameEquivalence.cross_symm _ _ _ _ (shifted_chart m d (m*H) u v hm hd))

#print axioms shifted_data
#print axioms shifted_difference
#print axioms sigma_numerator

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaEndpoint
