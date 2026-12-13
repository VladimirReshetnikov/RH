import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaBandClock

/-! Separate both neighboring samples from the central sample on the scale 3^(T−2) for each normalizer ceiling T ≥ 3. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandLarge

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
open TerminalVacuumJacobiNormalizer (tailClock gaussianClock phaseFloor)
open TerminalVacuumJacobiOriginSchedule (ceiling lateIndex)
open GaussianEulerDecayMesh (observation)
open TerminalVacuumJacobiDyadicDecay (decay_at)
open CharacterRootUnitReserve (root_sample_unit_reserve)
open TerminalVacuumJacobiSigmaBandOrbit (band)
open TerminalVacuumJacobiSigmaBandTimes (divisor argument floor separation)
open TerminalVacuumJacobiOriginFloor (decay_floor)
open TerminalVacuumJacobiSigmaPhaseFloor (phase_floor)
open GaussianRationalMetric (qsub)
open GaussianDominantPairAlgebra (radiusPoint)
open TerminalVacuumJacobiSigmaBandClock (index scale reserve paid)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

theorem center_floor (p q N c d k : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (phaseClock n) p)
    (hq : Γ ⊢[PRAAx] le (num 8*scale k) (unit q))
    (hk : Γ ⊢[PRAAx] floor c d ≐ succ (succ k))
    (ht : Γ ⊢[PRAAx] le (num 9*argument c (offset true N b zero)) (ceiling c d*divisor N d)) :
    Γ ⊢[PRAAx] lower (center p q N c d a b) (num 21) (num 32*scale k) := by
  let A := argument c (offset true N b zero)
  let D := divisor N d
  have e : Γ ⊢[PRAAx] ceiling c d ≐ succ (succ (succ k)) := congrSucc hk
  have h := le_congr (.eqRefl _) (congrMul e (.eqRefl D)) ht
  have cut : Γ ⊢[PRAAx] le A (succ k*D) := by
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 9) by ipra_le!)
    ipra_le sl h+8*𝔞 k*𝔞 D+6*𝔞 D
  have raw := decay_floor q A D _ (den N d hN hd) cut hq
  have hO := order_positive N hN
  have r := phase_floor p _ _ hO (le_of_lt (remainder_range (phaseIndex N a b (mode true N b zero)) _ hO)) hp
  have hD : Γ ⊢[PRAAx] le one (num 8*scale k) :=
    Common.one_le_mul _ _ (by ipra_le!) (GaussianFactorBudget.power_positive _ _ (by ipra_le!))
  exact lower_congr (.eqRefl _) (by ipra_ring) (by ipra_ring)
    (product_lower _ _ _ _ _ _ hD (by ipra_le!) raw r)

theorem neighbor (p q N c d k : PTm n) (a b i : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le one d)
    (hp : Γ ⊢[PRAAx] le (num 552) p)
    (hq : Γ ⊢[PRAAx] le (num 32*unit (index k)) (unit q))
    (hk : Γ ⊢[PRAAx] floor c d ≐ succ (succ k))
    (ht : Γ ⊢[PRAAx] le (num 25*floor c d*divisor N d) (num 9*argument c (zabs (wave N b i)))) :
    Γ ⊢[PRAAx] bounded (sample p q N c d a b i) one (num 6*scale k) := by
  let D := divisor N d
  let V := unit q
  let U := unit (index k)
  let S := scale k
  have h := le_congr (congrMul (congrMul (.eqRefl _) hk) (.eqRefl D)) (.eqRefl _) ht
  have cut : Γ ⊢[PRAAx] le (index k*D) (argument c (zabs (wave N b i))) := by
    apply Common.mul_cancel_le (show Γ ⊢[PRAAx] le one (num 9) by ipra_le!)
    unfold index
    ipra_le sl h+7*𝔞 k*𝔞 D+5*𝔞 D
  have raw := decay_at _ _ _ q (den N d hN hd) cut
  have hO := order_positive N hN
  have ph := root_sample_unit_reserve p _ _ hO (le_of_lt (remainder_range (phaseIndex N a b i) _ hO)) hp
  have v := Common.one_le_mul _ _ (unit_positive (Γ := Γ) (index k)) (unit_positive q)
  have h64 : Γ ⊢[PRAAx] le one (num 64) := by ipra_le!
  have hS : Γ ⊢[PRAAx] le one S := GaussianFactorBudget.power_positive _ _ (by ipra_le!)
  refine bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ v h64)
    (Common.one_le_mul _ _ (by ipra_le!) hS) ?_ (bounded_product _ _ _ _ _ _ v h64 raw ph)
  ipra_le 60*𝔞 V*sl (reserve (Γ := Γ) k)+25*𝔞 S*sl hq+4*𝔞 U*𝔞 V+65*𝔞 S*𝔞 V+20*𝔞 S*𝔞 U

#print axioms center_floor
#print axioms neighbor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaBandLarge
