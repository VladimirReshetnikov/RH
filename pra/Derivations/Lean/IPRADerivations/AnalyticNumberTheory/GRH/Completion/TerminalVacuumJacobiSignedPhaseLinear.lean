import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiPhaseLinear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumSignedPhaseAdd
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootConjugateComplement
import IPRADerivations.Foundations.SignedMagnitude

/-! Both signs of the actual wrapped Jacobi increment use the same
local pi normalization. Signed subtraction at zero remains a literal
native remainder. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedPhaseLinear

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.DiophantineNumberTheory.SignedEuclidean (remainder natural_divmod)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootConjugateComplement (conjugateBudget complementary_root_residue)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianFourierPhasePoint (point point_imaginary point_negate)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_same)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalSyntheticDivision (qone qadd_congr)
open TerminalVacuumJacobiPhaseLinear (angleNumerator angleDenominator positive_step)
open TerminalVacuumSignedPhaseAdd (remainder_nat remainder_neg_nat)
open TwistThetaGaussianSchedule (pi_guard)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Foundations.SignedMagnitude (signed)

def budget (x : PTm n) := TerminalVacuumJacobiPhaseLinear.budget x+conjugateBudget

/-- A signed phase increment uses its signed imaginary linear term at
the original pi coefficient snapshot, with explicit quadratic error. -/
theorem signed_step (negative : Bool) (p t h g P x : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hg : Γ ⊢[PRAAx] le (num 8*g) P)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) (hh : Γ ⊢[PRAAx] le t h) :
    let A := angleNumerator h g
    let B := angleDenominator h P
    Γ ⊢[PRAAx] distanceBounded (rootSample p P (remainder (signed negative g) P))
      (qadd qone (point negative A B)) ((A*A)*unit t+budget x*(B*B)) ((B*B)*unit t) := by
  intro A B
  let D := B*B
  let U := unit t
  have hB : Γ ⊢[PRAAx] le one B := Common.one_le_mul _ _ hP (pi_guard h).andE₁
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_mul _ _ hB hB
  have hU := unit_positive (Γ := Γ) t
  have core := positive_step p t h g P x hP hg hp hh
  cases negative
  · have read : Γ ⊢[PRAAx] rootSample p P (rem g P) ≐ rootSample p P (remainder (signed false g) P) := by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl p,.eqRefl P,(remainder_nat P g hP).eqSymm] using [subst_rootSample,signed]
    exact distance_radius_mono_same (Common.one_le_mul _ _ hD hU)
      (by unfold budget; ipra_le!) (distance_congr read (.eqRefl _) (.eqRefl _) (.eqRefl _) core)
  · have r := le_of_lt (natural_divmod g P hP).andE₂
    have read : Γ ⊢[PRAAx] rootSample p P (rem (monus P (rem g P)) P) ≐
        rootSample p P (remainder (signed true g) P) := by
      ipra_congr (rootSample (var 0) (var 1) (var 2) : PTm 3)
        with [.eqRefl p,.eqRefl P,(remainder_neg_nat P g hP).eqSymm] using [subst_rootSample,signed]
    let v := point false A B
    have shifted := complementary_root_residue p P (rem g P) t hP r hp
    have reflected := GaussianRationalConjugation.point_distance _ _ _ _ (Common.one_le_mul _ _ hD hU) core
    have linear := (GaussianRationalConjugation.point_add qone v).eqTrans
      (qadd_congr GaussianRationalConjugation.point_one ((point_imaginary false A B hB).eqTrans (point_negate A B hB)))
    have first := distance_congr read (.eqRefl _) (.eqRefl _) (one_mul U).eqSymm shifted
    have folded := GaussianRationalDistanceOrder.distance_triangle_common_factor _ _ _ _ one _ D U
      (le_refl one) hD hU first reflected
    have radius : Γ ⊢[PRAAx] conjugateBudget*D+
        ((A*A)*U+TerminalVacuumJacobiPhaseLinear.budget x*D)*one ≐ (A*A)*U+budget x*D := by
      unfold budget
      ipra_ring
    exact distance_congr (.eqRefl _) linear radius (congrMul (one_mul D) (.eqRefl _)) folded

#print axioms signed_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSignedPhaseLinear
