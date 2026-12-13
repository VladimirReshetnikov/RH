import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightPhase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightRadial

/-! The displaced gauge approaches the fixed half-period damping.
Its rotation is governed by the product of the doubled real coordinate
and the vertical one, even for a negative phase. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightGauge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_neg zabs_scale zabs_congr)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEulerDecayGlobalIncrement (observation_bound)
open GaussianEulerDecayMesh (observation)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianReciprocalHorner (qmul_one_right)
open TerminalVacuumJacobiChartOverlap (gF gData tF)
open TerminalVacuumJacobiCoefficient (numerator denominator coefficient_range)
open TerminalVacuumJacobiGaugeCoordinates (phaseCorrection radialCorrection)
open TerminalVacuumJacobiGaugeName (name_at snapshot)
open TerminalVacuumJacobiGaugeSamples (rotation denominator_positive)
open TerminalVacuumJacobiGaugeTransition (radialGap)
open TerminalVacuumJacobiHermitianBasis (holomorphic_phase)
open TerminalVacuumJacobiSigmaNormalize (damping)
open TerminalVacuumJacobiSigmaWeightDecay (small_square cost)
open TerminalVacuumJacobiSigmaWeightPhase (phase_close)
open TerminalVacuumJacobiSigmaWeightRadial (radial_close)
open TerminalVacuumJacobiSignedGeometry (size realCoordinate)
open TerminalVacuumJacobiSummand (phaseOrder order_positive)
open TerminalVacuumJacobiTransitionName (against_name budget)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)
local notation "phaseCost" => TerminalVacuumJacobiSigmaWeightPhase.cost

def error (d H : PTm n) := two*phaseCost+cost d+budget d (radialGap zero (one*H))

private theorem phase_small (m U : PTm n) (u v : ZT n)
    (hU : Γ ⊢[PRAAx] le one U) (h : Γ ⊢[PRAAx] le (U*size u v) m) :
    Γ ⊢[PRAAx] le (U*(num 8*zabs (-phaseCorrection u v))) (phaseOrder (two*m)) := by
  let x := zabs (realCoordinate u v)
  let y := zabs v
  have mag : Γ ⊢[PRAAx] zabs (-phaseCorrection u v) ≐ num 4*(x*y) :=
    (zabs_neg _).eqTrans ((zabs_congr (ZT.toZ_eq (holomorphic_phase _ _))).eqTrans
      ((zabs_scale _ _).eqTrans (congrMul (.eqRefl _) (LeanProofs.IPRA.Foundations.GapDecision.zabs_mul _ _))))
  have pay : Γ ⊢[PRAAx] le (U*(num 8*(num 4*(x*y)))) (phaseOrder (two*m)) := by
    have sq := small_square U (x+y) m h hU
    unfold phaseOrder
    ipra_le 64*sl sq+𝔞 U*(64*𝔞 x^2+96*𝔞 x*𝔞 y+64*𝔞 y^2)
  exact le_congr (congrMul (.eqRefl _) (congrMul (.eqRefl _) mag.eqSymm)) (.eqRefl _) pay

theorem gauge_close (m d H t j : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (small : Γ ⊢[PRAAx] le (unit t*size u v) m) (late : Γ ⊢[PRAAx] le t j) :
    Γ ⊢[PRAAx] distanceBounded (ap2 gF j (gData (two*m) d (m*H) u v))
      (ap2 tF j (damping d H)) (error d H) (unit t) := by
  let p := snapshot d (m*H) j
  let A := numerator d p*radialCorrection (m*H) v
  let D := TerminalVacuumJacobiGaugeSamples.denominator (two*m) (denominator p)
  have hU := unit_positive (Γ := Γ) t
  have hN := Common.one_le_mul _ _ Common.one_le_two hm
  have hp : Γ ⊢[PRAAx] le t p := le_trans late (le_add_right _ _)
  have hD := denominator_positive (two*m) (denominator p) hN (coefficient_range d p hd).andE₁
  have rot := phase_close (phasePrecisionFloor p) t _ _ (order_positive _ hN)
    (phase_small m (unit t) u v hU small) (add_le_add_right _ hp)
  have phi := distance_mul_left_one hU (observation_bound p A D hD) rot
  have can : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (observation A D p) :=
    GaussianRadiusExponentialName.sample_canonical _ _ _ _
  have h := distance_congr (name_at j (two*m) d (m*H) u v).eqSymm (qmul_one_right _ can)
    (.eqRefl _) (.eqRefl _) phi
  have rad := radial_close m d H t p v hm hd (le_trans (mul_le_mul_left _ (le_add_left _ _)) small) hp
  have endp := against_name p p (two*one) d zero (one*H) t j
    (Common.one_le_mul _ _ Common.one_le_two (le_refl _)) hd hp hp late
  exact distance_triangle_same _ _ _ _ _ _ hU (distance_triangle_same _ _ _ _ _ _ hU h rad) endp

#print axioms gauge_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightGauge
