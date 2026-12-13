import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaHalfWave

/-! The two adjacent half-period modes together cost at most 34/64. The dyadic Gaussian clock pays both observation errors. -/

set_option autoImplicit false
set_option maxHeartbeats 210000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfNeighbor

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
open TerminalVacuumJacobiSigmaHalfWave (midway offsets peak)
open TerminalVacuumJacobiNormalizer (tailClock gaussianClock phaseFloor)
open TerminalVacuumJacobiOriginSchedule (ceiling lateIndex)
open GaussianEulerDecayMesh (observation)
open TerminalVacuumJacobiDyadicDecay (decay_at)
open CharacterRootUnitReserve (root_sample_unit_reserve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem late (q c d L : PTm n) (hq : Γ ⊢[PRAAx] le (tailClock c d L) (unit q)) :
    Γ ⊢[PRAAx] le (num 256) (unit q) := by
  have ht : Γ ⊢[PRAAx] le (num 3) (lateIndex c d L) := by
    unfold lateIndex ceiling
    ipra_le!
  have room := GaussianExponentialReference.unit_monotone ht
  exact le_trans (le_congr (by ipra_ring)
    (congrMul (.eqRefl (num 32)) (pw_numeral 2 3).eqSymm)
    (le_refl (num 32*num 8))) (le_trans (mul_le_mul_left (num 32) room) hq)

theorem neighbor (p q N c d : PTm n) (a b i : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hd : Γ ⊢[PRAAx] le one d) (scale : Γ ⊢[PRAAx] le (two*d) c)
    (hp : Γ ⊢[PRAAx] le (num 552) p) (hq : Γ ⊢[PRAAx] le (num 256) (unit q))
    (h : Γ ⊢[PRAAx] zabs (wave N b i) ≐ two*N) :
    Γ ⊢[PRAAx] bounded (sample p q N c d a b i) (num 17) (num 64) := by
  let X := zabs (wave N b i)
  let D := d*((two*N)*(two*N))
  have hD := den N d hN hd
  have time : Γ ⊢[PRAAx] le (two*D) (c*(X*X)) := le_congr (by unfold D; ipra_ring)
    (congrMul (.eqRefl c) (congrMul h h)).eqSymm (mul_le_mul_right _ scale)
  have raw := decay_at two _ _ q hD time
  have hO := order_positive N hN
  have ph := root_sample_unit_reserve p _ _ hO (le_of_lt (remainder_range (phaseIndex N a b i) _ hO)) hp
  have v := Common.one_le_mul _ _ (unit_positive (Γ := Γ) two) (unit_positive q)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_le!
  refine bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ v h64) h64 ?_
    (bounded_product _ _ _ _ _ _ v h64 raw ph)
  have eq : Γ ⊢[PRAAx] unit two ≐ num 4 := pw_numeral 2 2
  ipra_le 192*sl hq+15872 using rw [natEq eq]; ipra_simps; ring

theorem adjacent_bound (p q N c d : PTm n) (a b : ZT n) (hN : Γ ⊢[PRAAx] le one N)
    (hd : Γ ⊢[PRAAx] le one d) (scale : Γ ⊢[PRAAx] le (two*d) c)
    (hp : Γ ⊢[PRAAx] le (num 552) p) (hq : Γ ⊢[PRAAx] le (num 256) (unit q))
    (h : Γ ⊢[PRAAx] midway N b) :
    Γ ⊢[PRAAx] bounded (adjacent p q N c d a b) (num 34) (num 64) := by
  have e := (offsets N b hN h).andE₂
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (MetricTactics.bounded_sum_same (by ipra_le!)
      (neighbor p q N c d a b _ hN hd scale hp hq e.andE₁)
      (neighbor p q N c d a b _ hN hd scale hp hq e.andE₂))

#print axioms late
#print axioms neighbor
#print axioms adjacent_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaHalfNeighbor
