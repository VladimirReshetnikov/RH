import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.HalfTurnReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiLatticeRows
import IPRADerivations.Core.AlgebraTactics

/-! The two signs of a Jacobi mode have equal radial weights on the
real axis. At the real half-period their phases differ by half a turn. -/

set_option autoImplicit false
set_option maxHeartbeats 350000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHalfPeriodPhase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.MinkowskiCenters (integer_cancel)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (euclidean quotient remainder remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_neg)
open CharacterHalfTurnReadback (halfTurnClock half_turn_near_negative_one)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open CharacterRootWrappedProduct (root_sample_bounded)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierMomentCommonGrid (weight subst_weight)
open GaussianRationalHorner (qmul qadd qzero)
open GaussianRationalMetric (bounded distanceBounded qnegative qsub)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalMatrixFiniteSums (negative_as_minusOne)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_associative)
open TerminalVacuumJacobiIndex (mode stepIndex paired)
open TerminalVacuumJacobiSummand (wave halfIndex phaseIndex phaseOrder sample)
open TerminalVacuumSignedPhaseAdd (budget remainder_nat phase_product)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "Z0" => ZT.ofNat zero
local notation "Z1" => ZT.ofNat one
local notation "O" => phaseOrder (two : PTm n)
local notation "C" => pw (num 3) (num 8)

def rowCost : PTm n := num 3*(budget+C)
def clock (t : PTm n) : PTm n := halfTurnClock O t

private theorem quotient_at_zero : Γ ⊢[PRAAx] ZT.eq (quotient Z0 (two : PTm n)) Z0 := by
  have balance := (euclidean Z0 two (Common.one_le_two (Γ := Γ))).andE₁
  have digit := (remainder_nat two zero (Common.one_le_two (Γ := Γ))).eqTrans (rem_zero two)
  apply integer_cancel two _ _ Common.one_le_two
  ipra_lc -ZT.toZ_eq balance-natEq digit

private theorem mode_at (back : Bool) (j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (mode back two Z0 j) (stepIndex back j) := by
  ipra_lc [mode] -ZT.toZ_eq quotient_at_zero

theorem wave_opposite (j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq (wave two Z0 (mode true two Z0 j)) (-(wave two Z0 (mode false two Z0 j))) := by
  apply ZT.derive
  simp only [wave,halfIndex,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,ZT.toZ_neg,
    ZT.toZ_eq (mode_at false j),ZT.toZ_eq (mode_at true j),stepIndex, ite_true, Bool.false_eq_true, ite_false]
  ipra_simps
  ring

theorem opposite_turn (j : PTm n) :
    Γ ⊢[PRAAx] ZT.eq
      (phaseIndex two Z1 Z0 (mode false two Z0 j) -
        (ZT.ofNat (num 32)+phaseIndex two Z1 Z0 (mode true two Z0 j)))
      (ZT.ofNat O*ZT.ofNat j) := by
  apply ZT.derive
  have opposite := ZT.toZ_eq (wave_opposite (Γ := Γ) j)
  simp only [phaseIndex,opposite,halfIndex,phaseOrder,ZT.toZ_add,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,
    ZT.toZ_eq (mode_at false j),ZT.toZ_eq (mode_at true j),stepIndex, ite_true, Bool.false_eq_true, ite_false]
  ipra_simps
  ring

/-- Two original angular observations with half-turn difference have
opposite values up to the explicitly funded phase error. -/
theorem phase_opposite (p t : PTm n) (a b k : ZT n)
    (hp : Γ ⊢[PRAAx] le (clock t) p)
    (rel : Γ ⊢[PRAAx] ZT.eq (a-(ZT.ofNat (num 32)+b)) (ZT.ofNat O*k)) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p O (remainder a O))
      (qnegative (rootSample p O (remainder b O))) (budget+C) (unit t) := by
  let U := rootSample p O (remainder b O)
  let T := rootSample p O (remainder (ZT.ofNat (num 32)) O)
  have hO : Γ ⊢[PRAAx] le one O := by unfold phaseOrder; ipra_le!
  have h32 : Γ ⊢[PRAAx] lt (num 32) O := by unfold phaseOrder; ipra_le!
  have lower : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p := by
    unfold clock halfTurnClock phasePrecisionFloor at hp
    exact le_trans (add_le_add_right _ (le_trans (le_add_right _ _) (le_add_right _ _))) hp
  have product := phase_product p O t (ZT.ofNat (num 32)) b hO lower
  have eq := phase_congr p O _ _ _ hO rel
  have first := distance_symmetric _ _ _ _ (unit_positive t)
    (distance_congr (.eqRefl _) eq.eqSymm (.eqRefl _) (.eqRefl _) product)
  have read : Γ ⊢[PRAAx] T ≐ rootSample p O (num 32) := by
    have rem32 := (remainder_nat O (num 32) hO).eqTrans
      ((div_mod_unique_at (Common.pos_of_one_le hO)
        (by ipra_ring : Γ ⊢[PRAAx] num 32 ≐ O*zero+num 32) h32).andE₂)
    unfold T
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl O,rem32] using [subst_rootSample]
  have half := half_turn_near_negative_one p O (num 32) t hO (by ipra_le!) h32
    (by unfold phaseOrder; ipra_ring) hp
  have cap := root_sample_bounded p O (remainder b O) hO (le_of_lt (remainder_range _ _ hO))
  have second := distance_mul_left_one (unit_positive t) cap
    (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) half)
  have commute := qmul_commutative (Γ := Γ) U T
  have neg := (qmul_commutative (Γ := Γ) U (qnegative GaussianRationalSyntheticDivision.qone)).eqTrans
    (negative_as_minusOne U).eqSymm
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive t) first
    (distance_congr commute neg (Common.mul_one_right C) (.eqRefl _) second)

#print axioms wave_opposite
#print axioms opposite_turn
#print axioms phase_opposite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiHalfPeriodPhase
