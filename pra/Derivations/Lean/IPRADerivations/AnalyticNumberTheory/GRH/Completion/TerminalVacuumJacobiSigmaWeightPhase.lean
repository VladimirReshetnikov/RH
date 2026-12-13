import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaWeightDecay
import IPRADerivations.Analysis.Polynomials.RootFinding.FundamentalTheorem.Trajectory.GaussianGeneralFTATelescope

/-! Use the signed linear estimate for a wrapped root of unity.
Only the magnitude of its signed index enters the error budget. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightPhase

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open CharacterRootObservation (rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierPhasePoint (point_bound)
open GaussianGeneralFTATelescope (add_increment_distance)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_triangle_same)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalReciprocal (qone)
open TerminalVacuumJacobiNativeSlope (sign_cases)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator)
open TerminalVacuumJacobiSigmaWeightDecay (small_square)
open TerminalVacuumJacobiSignedPhaseLinear (signed signed_step budget)
open TerminalVacuumSignedPhaseMod (phase_congr)
open TwistThetaDetectorPanelSchedule (pi_sample_upper)
open TwistThetaGaussianSchedule (pi_guard piDenominator piNumerator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

def cost : PTm n := (one+budget zero)+one

private theorem linear (p t g P : PTm n)
    (hg : Γ ⊢[PRAAx] le (unit t*(num 8*g)) P) :
    Γ ⊢[PRAAx] le (unit t*angleNumerator p g) (angleDenominator p P) := by
  unfold angleNumerator angleDenominator
  ipra_le 𝔞(piDenominator p)*sl hg + 2*𝔞(unit t)*𝔞 g*sl (pi_sample_upper (Γ := Γ) p)

private theorem signed_close (negative : Bool) (p t P : PTm n) (a : ZT n)
    (hP : Γ ⊢[PRAAx] le one P) (ha : Γ ⊢[PRAAx] le (unit t*(num 8*zabs a)) P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p)
    (sign : Γ ⊢[PRAAx] ZT.eq a (signed negative (zabs a))) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p P (remainder a P)) qone cost (unit t) := by
  let g := zabs a
  let A := angleNumerator t g
  let B := angleDenominator t P
  have hU := unit_positive (Γ := Γ) t
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ hP (pi_guard t).andE₁
  have hg : Γ ⊢[PRAAx] le (num 8*g) P :=
    le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ hU)) ha
  have eq := phase_congr p P a (signed negative g) (ZT.ofNat zero) hP (by ipra_lc ZT.toZ_eq sign)
  have h := signed_step negative p t t g P zero hP hg hp (le_refl _)
  have paid := linear t t g P ha
  have norm := point_bound negative A B one (unit t) hB hU (le_congr (.eqRefl _) (one_mul _).eqSymm paid)
  have sq := small_square _ _ _ paid hU
  have pay : Γ ⊢[PRAAx] le (((A*A)*unit t+budget zero*(B*B))*unit t)
      ((one+budget zero)*((B*B)*unit t)) := by
    ipra_le 𝔞(unit t)*sl sq
  have hD := Common.one_le_mul _ _ (Common.one_le_mul _ _ hB hB) hU
  have rem := distance_radius_mono _ _ _ _ _ _ hD hU pay h
  exact distance_congr eq.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ hU rem (add_increment_distance qone _ _ _ norm))

theorem phase_close (p t P : PTm n) (a : ZT n)
    (hP : Γ ⊢[PRAAx] le one P) (ha : Γ ⊢[PRAAx] le (unit t*(num 8*zabs a)) P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (rootSample p P (remainder a P)) qone cost (unit t) := by
  ipra_cases (sign_cases a) as [pos,neg] with [hP,ha,hp]
  · exact signed_close false p t P a hP ha hp pos
  · exact signed_close true p t P a hP ha hp neg

#print axioms phase_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaWeightPhase
