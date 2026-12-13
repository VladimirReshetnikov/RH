import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakRotate

/-! At the shifted real half-period the two adjacent frequencies
have opposite sign relative to the center. This estimate uses the
literal angular and Gaussian clocks in both three-term sums. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakFilter

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterHalfTurnReadback (halfTurnClock)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianFourierMomentCommonGrid (weight)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalMetric (qnegative distanceBounded bounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open TerminalVacuumJacobiIndex (mode stepIndex)
open TerminalVacuumJacobiSigmaPeakOpposite (halfOrder opposite)
open TerminalVacuumJacobiSummand (phaseOrder order_positive phaseIndex halfIndex sample wave)
open TerminalVacuumSignedPhaseAdd (budget phase_product)
open TerminalVacuumSignedPhaseMod (phase_congr)
open GaussianRationalMetric (qsub)
open TerminalVacuumJacobiSigmaPeakRotate (phase delta weighted error)
open TerminalVacuumJacobiSigmaPeakWindow (center adjacent main)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def correction (B : PTm n) (b : ZT n) :=
  -(ZT.ofNat (num 8*B)*(ZT.ofNat (two*B)*halfIndex (mode true (two*B) b zero)+b))

def rotor (p B : PTm n) (b : ZT n) := phase p (two*B) (correction B b)

private theorem collect (u h f g : PTm n) :
    Γ ⊢[PRAAx] qadd (qmul u h) (qadd (qmul u f) (qmul u g)) ≐ qmul u (qadd h (qadd f g)) := by
  ipra_gauss_eq

private theorem signs (h f g : PTm n) :
    Γ ⊢[PRAAx] qadd h (qadd (qnegative f) (qnegative g)) ≐ qsub h (qadd f g) := by
  ipra_gauss_eq

theorem filter_bound (p q B c d t : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (halfTurnClock (phaseOrder (two*B)) t) p) :
    let N := two*B
    Γ ⊢[PRAAx] distanceBounded
      (qmul (rotor p B b) (main p q N c d (halfAddress B a) b))
      (qsub (center p q N c d a b) (adjacent p q N c d a b)) (num 6*error) (unit t) := by
  intro N
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  let x := halfAddress B a
  let u := correction B b
  have core := weighted false p q N c d t a b x (mode true N b zero) u (ZT.ofNat zero) hN hd hp (by
    simp only [delta,Bool.false_eq_true,if_false]
    ipra_lc [x,u,N,correction,phaseIndex,halfAddress])
  have plus := weighted true p q N c d t a b x (mode false N b zero) u (ZT.ofNat zero) hN hd hp (by
    simp only [delta,if_true,u,correction,N,mode,stepIndex,Bool.false_eq_true,if_false]
    ipra_lc [x,phaseIndex,halfOrder,halfIndex,halfAddress])
  have minus := weighted true p q N c d t a b x (mode true N b one) u (-ZT.ofNat one) hN hd hp (by
    simp only [delta,if_true,u,correction,N,mode,stepIndex]
    ipra_lc [x,phaseIndex,phaseOrder,halfOrder,halfIndex,halfAddress])
  have hU := unit_positive (Γ := Γ) t
  exact distance_congr (collect _ _ _ _) (signs _ _ _) (by ipra_ring) (.eqRefl _)
    (QSumTactics.qsum_distance_add_same hU core (QSumTactics.qsum_distance_add_same hU plus minus))

#print axioms filter_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakFilter
