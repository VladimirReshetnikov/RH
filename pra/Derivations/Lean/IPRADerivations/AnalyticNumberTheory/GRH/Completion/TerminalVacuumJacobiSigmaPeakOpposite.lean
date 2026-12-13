import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaPeakSample

/-! Two angular samples differing by a half turn are opposite
up to a common explicit error, at any positive CM denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 470000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakOpposite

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

open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumSignedPhaseAdd (budget remainder_nat phase_product)
open TerminalVacuumSignedPhaseMod (phase_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "C" => pw (num 3) (num 8)
def halfOrder (N : PTm n) := num 8*(N*N)

theorem opposite (p N t : PTm n) (a b k : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] le (halfTurnClock (phaseOrder N) t) p)
    (rel : Γ ⊢[PRAAx] ZT.eq (a-(ZT.ofNat (halfOrder N)+b)) (ZT.ofNat (phaseOrder N)*k)) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p (phaseOrder N) (remainder a (phaseOrder N)))
      (qnegative (rootSample p (phaseOrder N) (remainder b (phaseOrder N)))) (budget+C) (unit t) := by
  let U := rootSample p (phaseOrder N) (remainder b (phaseOrder N))
  let T := rootSample p (phaseOrder N) (remainder (ZT.ofNat (halfOrder N)) (phaseOrder N))
  have hO := order_positive N hN
  have he : Γ ⊢[PRAAx] le one (halfOrder N) := Common.one_le_mul _ _ (by ipra_le!) (Common.one_le_mul _ _ hN hN)
  have h32 : Γ ⊢[PRAAx] lt (halfOrder N) (phaseOrder N) := by unfold phaseOrder; unfold halfOrder at *; ipra_le sl he + 0
  have lower : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p := by
    unfold halfTurnClock phasePrecisionFloor at hp
    exact le_trans (add_le_add_right _ (le_trans (le_add_right _ _) (le_add_right _ _))) hp
  have product := phase_product p (phaseOrder N) t (ZT.ofNat (halfOrder N)) b hO lower
  have eq := phase_congr p (phaseOrder N) _ _ _ hO rel
  have first := distance_symmetric _ _ _ _ (unit_positive t)
    (distance_congr (.eqRefl _) eq.eqSymm (.eqRefl _) (.eqRefl _) product)
  have read : Γ ⊢[PRAAx] T ≐ rootSample p (phaseOrder N) (halfOrder N) := by
    have rem32 := (remainder_nat (phaseOrder N) (halfOrder N) hO).eqTrans
      ((div_mod_unique_at (Common.pos_of_one_le hO)
        (by ipra_ring : Γ ⊢[PRAAx] halfOrder N ≐ (phaseOrder N)*zero+halfOrder N) h32).andE₂)
    unfold T
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl (phaseOrder N),rem32] using [subst_rootSample]
  have half := half_turn_near_negative_one p (phaseOrder N) (halfOrder N) t hO he h32
    (by unfold phaseOrder halfOrder; ipra_ring) hp
  have cap := root_sample_bounded p (phaseOrder N) (remainder b (phaseOrder N)) hO (le_of_lt (remainder_range _ _ hO))
  have second := distance_mul_left_one (unit_positive t) cap
    (distance_congr read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) half)
  have commute := qmul_commutative (Γ := Γ) U T
  have neg := (qmul_commutative (Γ := Γ) U (qnegative GaussianRationalSyntheticDivision.qone)).eqTrans
    (negative_as_minusOne U).eqSymm
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive t) first
    (distance_congr commute neg (Common.mul_one_right C) (.eqRefl _) second)

#print axioms opposite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaPeakOpposite
