import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPhaseScale
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPhaseInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaZeroGauge

/-! Use the same inverse phase on both meshes, after identifying
the zero-height gauges with the same signed phase. Their shifted
chart values then recover the twisted section on each grid. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaTwistedScale

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_symm cross_trans)
open GaussianNameRingLaws (oneF)
open TerminalVacuumJacobiChartOverlap (cF cData gF gData)
open TerminalVacuumJacobiCoordinateScale (scaled)
open TerminalVacuumJacobiGaugeCoordinates (phaseCorrection)
open TerminalVacuumJacobiNamedPhaseAdd (data name mulData)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSigmaChartScale (shifted_scale)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaName (twistedF twistedData twisted_name)
open TerminalVacuumJacobiSigmaPhaseScale (phase_scale)
open TerminalVacuumJacobiSigmaShiftChart (shifted_chart)
open TerminalVacuumJacobiSigmaZeroGauge (gauge_phase)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem extract (B d J P : PTm n) (a b z : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) (hP : Γ ⊢[PRAAx] le one P)
    (same : Γ ⊢[PRAAx] crossEquivalent gF nameF (gData (two*B) d J a b) (data P (-z))) :
    Γ ⊢[PRAAx] crossEquivalent twistedF (multiplyF nameF cF)
      (twistedData B d a b)
      (multiplyData nameF cF (data P z) (cData (two*B) d J (halfAddress B a) b)) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hg := TerminalVacuumJacobiGaugeName.point_name (two*B) d J a b hN hd
  have hi := name P z hP
  have inv := TerminalVacuumJacobiSigmaPhaseInverse.inverse P zero z hP
  have unit : Γ ⊢[PRAAx] crossEquivalent (multiplyF nameF gF) oneF
      (multiplyData nameF gF (data P z) (gData (two*B) d J a b)) zero := by
    ipra_name_ring with [hg,hi,name P (-z) hP,same,inv] using [gData,gF,mulData]
  have hc := TerminalVacuumJacobiGaugeValueName.point_name (two*B) d J (halfAddress B a) b hN hd
  have h := shifted_chart B d J a b hB hd
  dsimp only at h
  ipra_name_ring with [cross_symm _ _ _ _ h,hg,twisted_name B d a b hB hd,hc,hi,unit] using [cData,cF,gData,gF]

theorem twisted_scale (m B d : PTm n) (a b : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent twistedF twistedF
      (twistedData (m*B) d (scaled m a) (scaled m b)) (twistedData B d a b) := by
  let P := phaseOrder (two*B)
  let z := phaseCorrection a b
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hP := order_positive _ hN
  have hM := Common.one_le_mul _ _ hm hB
  have hD := Common.one_le_mul _ _ Common.one_le_two hM
  have src := gauge_phase (two*B) d zero a b hN hd (.eqRefl _)
  have dst := cross_trans _ _ _ _ _ _
    (gauge_phase (two*(m*B)) d (m*zero) (scaled m a) (scaled m b) hD hd (mul_zero m))
    (phase_scale m B a b hm hB)
  have left := extract (m*B) d (m*zero) P (scaled m a) (scaled m b) z hM hd hP dst
  have right := extract B d zero P a b z hB hd hP src
  refine cross_trans _ _ _ _ _ _ left (cross_trans _ _ _ _ _ _ ?_ (cross_symm _ _ _ _ right))
  have same := shifted_scale m B d zero a b hm hB hd
  ipra_name_ring with [name P z hP,same] using [cData,cF]

#print axioms twisted_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaTwistedScale
