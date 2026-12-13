import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandSelection
import IPRADerivations.Analysis.Euler.Integration.Decay.Quadrature.GaussianEulerDecayQuadratureAtZero

/-! At a vertical half-period the central Gaussian sample is exactly one. The two neighbors have absolute offset two whole mesh widths. -/

set_option autoImplicit false
set_option maxHeartbeats 205000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfWave

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalReciprocal (bounded_product bound_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder euclidean remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_neg)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiSummand (wave halfIndex sample phaseIndex phaseOrder order_positive)
open TerminalVacuumJacobiSigmaPeakWave (offset)
open TerminalVacuumJacobiSigmaPeakWindow (center adjacent main truncate)
open TerminalVacuumJacobiOriginFloor (phaseClock)
open TerminalVacuumJacobiOriginSchedule (lowerDenominator)
open private den from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakSample
open GaussianEulerDecayMesh (observation subst_observation)
open GaussianEulerDecayQuadratureAtZero (zero_observation)
open private wave_centered centeredOffset from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiWaveRange

variable {n : ℕ} {Γ : List (Fm PTm n)}

def midway (N : PTm n) (b : ZT n) := two*remainder b N ≐ N

theorem offsets (N : PTm n) (b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (h : Γ ⊢[PRAAx] midway N b) :
    Γ ⊢[PRAAx] (offset true N b zero ≐ zero) ⋏
      (offset false N b zero ≐ two*N) ⋏ (offset true N b one ≐ two*N) := by
  have c := wave_centered true N zero b hN
  have x := wave_centered false N zero b hN
  have y := wave_centered true N one b hN
  simp only [stepIndex,if_true,Bool.false_eq_true,if_false] at c x y
  unfold midway at h
  have hc : Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b zero)) (ZT.ofNat zero) := by
    ipra_lc [centeredOffset] ZT.toZ_eq c+natEq h
  have hx : Γ ⊢[PRAAx] ZT.eq (wave N b (mode false N b zero)) (ZT.ofNat (two*N)) := by
    ipra_lc [centeredOffset] ZT.toZ_eq x+natEq h
  have hy : Γ ⊢[PRAAx] ZT.eq (wave N b (mode true N b one)) (-ZT.ofNat (two*N)) := by
    ipra_lc [centeredOffset] ZT.toZ_eq y+natEq h
  exact .andI ((zabs_congr (ZT.toZ_eq hc)).eqTrans (zabs_ofNat _)) (.andI
    ((zabs_congr (ZT.toZ_eq hx)).eqTrans (zabs_ofNat _))
    ((zabs_congr (ZT.toZ_eq hy)).eqTrans ((zabs_neg _).eqTrans (zabs_ofNat _))))

theorem peak (p q N c d : PTm n) (a b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hd : Γ ⊢[PRAAx] le one d) (hp : Γ ⊢[PRAAx] le (phaseClock n) p)
    (h : Γ ⊢[PRAAx] midway N b) :
    Γ ⊢[PRAAx] lower (center p q N c d a b) (num 3) (num 4) := by
  let D := d*((two*N)*(two*N))
  let A := offset true N b zero
  have e : Γ ⊢[PRAAx] A ≐ zero := (offsets N b hN h).andE₁
  have eq : Γ ⊢[PRAAx] observation (c*(A*A)) D q ≐ observation zero D q := by
    ipra_congr (observation (var 0) (var 1) (var 2) : PTm 3) with
      [(congrMul (.eqRefl c) (congrMul e e)).eqTrans (by ipra_ring),.eqRefl D,.eqRefl q]
      using [subst_observation]
  have hO := order_positive N hN
  have ph := TerminalVacuumJacobiSigmaPhaseFloor.phase_floor p _ _ hO
    (le_of_lt (remainder_range (phaseIndex N a b (mode true N b zero)) _ hO)) hp
  have raw := lower_congr (eq.eqTrans (zero_observation D q (den N d hN hd))).eqSymm (.eqRefl _) (.eqRefl _)
    (TerminalVacuumJacobiSigmaPhaseFloor.radius_floor one one (le_refl one))
  exact lower_congr (.eqRefl _) (one_mul _) (one_mul _)
    (product_lower _ _ _ _ _ _ (le_refl one) (by ipra_le!) raw ph)

#print axioms offsets
#print axioms peak

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfWave
