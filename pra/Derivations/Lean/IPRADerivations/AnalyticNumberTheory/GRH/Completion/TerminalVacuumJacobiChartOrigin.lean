import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiChartTransitionInverse
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Euler.ChangedLevelPrimeIdentity

/-! The value of the holomorphic chart at zero is exactly its
point-independent damping constant. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiChartOrigin

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg)
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder residue borrow)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open ChangedLevelPrimeIdentity (root_at_zero)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayMesh (observation)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiChartOverlap (tF gF tData gData)
open TerminalVacuumJacobiCoefficient (numerator denominator)
open TerminalVacuumJacobiGaugeCoordinates (radialCorrection phaseCorrection)
open TerminalVacuumJacobiGaugeSamples (gauge rotation)
open TerminalVacuumJacobiGaugeTransition (radialGap transition)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "o" => ZT.ofNat zero

private theorem raw_origin (p q N c e H : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] gauge p q N c e H o o ≐ transition q N c e zero H := by
  let P := phaseOrder N
  let D := TerminalVacuumJacobiGaugeSamples.denominator N e
  let i : ZT n := -phaseCorrection o o
  have hi : Γ ⊢[PRAAx] ZT.eq (i-o) (ZT.ofNat P*o) := by ipra_lc [i,phaseCorrection]
  have turn := TerminalVacuumSignedPhaseMod.phase_congr p P i o o (order_positive N hN) hi
  have mod0 : Γ ⊢[PRAAx] remainder o P ≐ zero := by
    unfold remainder residue borrow
    change Γ ⊢[PRAAx] monus (rem zero P+sg (monus (rem zero P) (rem zero P))*P) (rem zero P) ≐ zero
    have e : Γ ⊢[PRAAx] monus (rem zero P+sg (monus (rem zero P) (rem zero P))*P) (rem zero P) ≐
        monus (zero+sg (monus zero zero)*P) zero := by
      ipra_congr (monus (var 0+sg (monus (var 0) (var 0))*var 1) (var 0) : PTm 2)
        with [rem_zero P,.eqRefl P] using [PTm.subst_monus,sg]
    have bitEq : Γ ⊢[PRAAx] sg (monus zero zero) ≐ sg zero := by
      ipra_congr (sg (var 0) : PTm 1) with [monus_self zero] using [sg]
    have bit := bitEq.eqTrans Signum.sg_zero
    have sum := (congrAdd (.eqRefl zero) ((congrMul bit (.eqRefl P)).eqTrans (zero_mul P))).eqTrans (zero_add zero)
    exact e.eqTrans ((congrMonus sum (.eqRefl zero)).eqTrans (monus_self zero))
  have phaseZero : Γ ⊢[PRAAx] rootSample p P (remainder o P) ≐ rootSample p P zero := by
    ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p,.eqRefl P,mod0] using [subst_rootSample]
  have phase : Γ ⊢[PRAAx] rotation p N i ≐ qone :=
    turn.eqTrans (phaseZero.eqTrans (root_at_zero p P (order_positive N hN)))
  have rad : Γ ⊢[PRAAx] c*radialCorrection H o ≐ c*radialGap zero H := by
    unfold radialCorrection radialGap zabs LeanProofs.IPRA.Probability.Variance.ad
    let B := monus (zero : PTm n) zero+monus zero zero
    change Γ ⊢[PRAAx] c*(num 4*monus (H*H) (B*B)) ≐ c*(num 4*monus (H*H) (zero*zero))
    have sum : Γ ⊢[PRAAx] monus zero zero+monus zero zero ≐ zero :=
      (congrAdd (monus_self zero) (monus_self zero)).eqTrans (zero_add zero)
    ipra_congr (var 0*(num 4*monus (var 1*var 1) (var 2)) : PTm 3)
      with [.eqRefl c,.eqRefl H,congrMul sum sum] using [PTm.subst_monus]
  exact (qmul_congr (.eqRefl _) phase).eqTrans
    ((qmul_one_right _ (GaussianRadiusExponentialName.sample_canonical _ _ _ _)).eqTrans
      (GaussianEulerDecayMesh.observation_numerator_congr _ _ D q rad))

private def budget (d H : PTm n) :=
  TerminalVacuumJacobiGaugeName.budget d H+TerminalVacuumJacobiTransitionName.budget d (radialGap zero H)

ipra_subst budget

/-- The origin gauge is the same native positive constant as the band
transition out of the height-zero chart. -/
theorem gauge_origin (N d H : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent gF tF (gData N d H o o) (tData N d zero H) := by
  refine equivalent_of_envelope _ _ _ _ (budget d H)
    (TerminalVacuumJacobiGaugeName.point_name N d H o o hN hd)
    (TerminalVacuumJacobiTransitionName.point_name N d zero H hN hd) ?_
  unfold rawDiagonal
  ipra_enter with [hN,hd] using [subst_budget,gData,tData,ZT.subst_ofNat]
  ipra_scope j sh Δ
  let p := phasePrecisionFloor j
  let M := sh N
  let d' := sh d
  let H' := sh H
  have left := TerminalVacuumJacobiGaugeName.against_name p j j M d' H' j j o o hN hd
    (le_refl j) (le_refl j) (le_refl p) (le_refl j)
  have right := TerminalVacuumJacobiTransitionName.against_name j j M d' zero H' j j hN hd
    (le_refl j) (le_refl j) (le_refl j)
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive j)
    (distance_symmetric _ _ _ _ (unit_positive j)
      (distance_congr (raw_origin p j M (numerator d' j) (denominator j) H' hN) (.eqRefl _) (.eqRefl _) (.eqRefl _) left)) right

#print axioms gauge_origin

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiChartOrigin
