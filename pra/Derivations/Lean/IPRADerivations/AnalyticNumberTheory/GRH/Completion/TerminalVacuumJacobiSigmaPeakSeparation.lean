import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakGap

/-! Quantitative separation of the two raw windows on every even grid. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakSeparation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder_range)
open CharacterHalfTurnReadback (halfTurnClock)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_radius_mono)
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TerminalVacuumJacobiNormalizer (gaussianClock phaseFloor)
open TerminalVacuumJacobiOriginSchedule (lowerDenominator)
open TerminalVacuumJacobiSigmaCoordinates (halfAddress)
open TerminalVacuumJacobiSigmaPeakFilter (rotor filter_bound)
open TerminalVacuumJacobiSigmaPeakRotate (error)
open TerminalVacuumJacobiSigmaPeakWindow (main truncate)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumJacobiWindow (window)
open private late_mono lower_den_positive from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiNormalizer

variable {n : ℕ} {Γ : List (Fm PTm n)}

def threshold (c d : PTm n) := num 128*lowerDenominator c d
def precision (c d : PTm n) := binaryLength (num 6*error*threshold c d)
def clock (N c d : PTm n) := phaseFloor n+halfTurnClock (phaseOrder N) (precision c d)

theorem separation (p q B c d L : PTm n) (a b : ZT n)
    (hB : Γ ⊢[PRAAx] le one B) (hd : Γ ⊢[PRAAx] le one d)
    (scale : Γ ⊢[PRAAx] le (two*d) c)
    (hp : Γ ⊢[PRAAx] le (clock (two*B) c d) p)
    (hq : Γ ⊢[PRAAx] le (gaussianClock c d (succ L)) (unit q))
    (hw : Γ ⊢[PRAAx] bounded (window p q (two*B) c d (succ (succ L)) a b) one (threshold c d))
    (hv : Γ ⊢[PRAAx] bounded (window p q (two*B) c d (succ (succ L)) (halfAddress B a) b) one (threshold c d)) :
    Γ ⊢[PRAAx] le one zero := by
  let N := two*B
  let t := precision c d
  have hN := Common.one_le_mul _ _ Common.one_le_two hB
  have hA := lower_den_positive (Γ := Γ) c d
  have hD : Γ ⊢[PRAAx] le one (threshold c d) := Common.one_le_mul _ _ (by ipra_le!) hA
  have ph : Γ ⊢[PRAAx] le (phaseFloor n) p := le_trans (le_add_right _ _) hp
  have late : Γ ⊢[PRAAx] le (num 552) p := le_trans (le_add_left _ _) ph
  have tail := le_trans (late_mono c d L _ (le_succ_self _)) (le_trans (le_add_right _ _) hq)
  have floor := TerminalVacuumJacobiSigmaPeakSample.peak p q N c d a b hN hd
    (le_trans (le_add_right _ _) ph) (le_trans (le_add_left _ _) hq)
  have filter := filter_bound p q B c d t a b hB hd (le_trans (le_add_left _ _) hp)
  have paid := (binary_length_correct (Γ := Γ) (num 6*error*threshold c d)).andE₁
  have short := distance_radius_mono _ _ _ _ one _ (unit_positive t) hD
    (le_congr (.eqRefl _) (one_mul _).eqSymm paid) filter
  have hP := order_positive N hN
  have rot : Γ ⊢[PRAAx] bounded (rotor p B b) (num 65) (num 64) :=
    CharacterRootUnitReserve.root_sample_unit_reserve p _ _ hP
      (le_of_lt (remainder_range _ _ hP)) late
  exact TerminalVacuumJacobiSigmaPeakGap.contradiction _ _ _ _ _ _ _ hA floor
    (truncate p q N c d L a b hN hd scale late tail)
    (truncate p q N c d L (halfAddress B a) b hN hd scale late tail) rot short hw hv

#print axioms separation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakSeparation
