import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaSimpleZero

/-! At height zero the clipped radial correction vanishes for
all signed coordinates. The remaining unit phase is observed on
its own native clock. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroGauge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder remainder_range)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootObservation (rootSample_canonical)
open CharacterRootPhaseCutoffs (phasePrecisionFloor productBudget)
open GaussianCoefficientNameBounds (unit_positive)
open GaussianEulerDecayMesh (observation_numerator_congr)
open GaussianEulerDecayQuadratureAtZero (zero_observation)
open GaussianNameEquivalence (crossEquivalent)
open GaussianNameRingLaws (equivalent_of_envelope)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_triangle_same)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open TerminalVacuumJacobiChartOverlap (gF gData)
open TerminalVacuumJacobiCoefficient (coefficient_range)
open TerminalVacuumJacobiGaugeCoordinates (phaseCorrection radialCorrection subst_phaseCorrection)
open TerminalVacuumJacobiGaugeName (point_name budget subst_budget)
open TerminalVacuumJacobiGaugeSamples (gauge rotation denominator denominator_positive)
open TerminalVacuumJacobiNamedPhaseAdd (name data subst_data)
open TerminalVacuumJacobiPhaseName (nameF)
open TerminalVacuumJacobiSummand (phaseOrder order_positive subst_phaseOrder)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem raw (p q N c e H : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (he : Γ ⊢[PRAAx] le one e) (hh : Γ ⊢[PRAAx] H ≐ zero) :
    Γ ⊢[PRAAx] gauge p q N c e H a b ≐ rotation p N (-phaseCorrection a b) := by
  let D := denominator N e
  have small : Γ ⊢[PRAAx] le (H*H) (zabs b*zabs b) :=
    le_congr ((congrMul hh hh).eqTrans (zero_mul zero)).eqSymm (.eqRefl _) (zero_le _)
  have diff : Γ ⊢[PRAAx] monus (H*H) (zabs b*zabs b) ≐ zero := small
  have eq : Γ ⊢[PRAAx] c*radialCorrection H b ≐ zero :=
    (congrMul (.eqRefl c) ((congrMul (.eqRefl (num 4)) diff).eqTrans (mul_zero _))).eqTrans (mul_zero _)
  have rad := (observation_numerator_congr _ _ D q eq).eqTrans (zero_observation D q (denominator_positive N e hN he))
  exact (qmul_congr rad (.eqRefl _)).eqTrans ((qmul_commutative _ _).eqTrans
    (qmul_one_right _ (rootSample_canonical _ _ _)))

theorem gauge_phase (N d H : PTm n) (a b : ZT n)
    (hN : Γ ⊢[PRAAx] le one N) (hd : Γ ⊢[PRAAx] le (num 5) d) (hh : Γ ⊢[PRAAx] H ≐ zero) :
    Γ ⊢[PRAAx] crossEquivalent gF nameF (gData N d H a b) (data (phaseOrder N) (-phaseCorrection a b)) := by
  refine equivalent_of_envelope _ _ _ _ (budget d H + productBudget)
    (point_name N d H a b hN hd) (name _ _ (order_positive _ hN)) ?_
  unfold rawDiagonal
  ipra_enter with [hN,hd,hh] using [gData,subst_data,subst_budget,productBudget,subst_phaseOrder,subst_phaseCorrection,ZT.subst_neg]
  ipra_scope j sh Δ shifting [N,d,H]
  let w := fun (x : ZT n) => x.subst (fun i => var i.succ)
  let i := -phaseCorrection (w a) (w b)
  let P := phaseOrder N'
  let p := phasePrecisionFloor j
  have hP := order_positive _ hN
  have left := TerminalVacuumJacobiGaugeName.against_name p j j N' d' H' j j (w a) (w b)
    hN hd (le_refl _) (le_refl _) (le_refl _) (le_refl _)
  have right := TerminalVacuumJacobiPhaseName.against_name p P (remainder i P) j j hP
    (le_of_lt (remainder_range _ _ hP)) (le_refl _) (le_refl _)
  have eq := raw p j N' (TerminalVacuumJacobiCoefficient.numerator d' j) _ H' (w a) (w b)
    hN (coefficient_range d' j hd).andE₁ hh
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive j)
    (distance_symmetric _ _ _ _ (unit_positive j) (distance_congr eq (.eqRefl _) (.eqRefl _) (.eqRefl _) left)) right

#print axioms gauge_phase

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaZeroGauge
