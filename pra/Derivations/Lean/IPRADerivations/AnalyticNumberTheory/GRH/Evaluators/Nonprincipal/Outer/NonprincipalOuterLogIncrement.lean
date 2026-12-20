import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Nonprincipal.Outer.NonprincipalOuterMeshExponential
import IPRADerivations.Analysis.Euler.HarmonicLogarithms.Algebra.HarmonicLogIncrement
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-!
# Consecutive integer inputs to the literal mesh logarithm

Both logarithms are aligned to one exact factorial denominator.
The difference is nonnegative and at most the reciprocal of the
smaller integer input.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterLogIncrement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Harmonic (S)
open GaussianDominantPairAlgebra (radiusPoint radius_represents)
open GaussianNaturalFraction (radius_add_same)
open GaussianRationalHorner (positive_product qadd qmul represents represents_congr)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open HarmonicLogIncrement (increment_at_radius increment_cleared_bound)
open NonprincipalOuterExponentialStep (outerScale outerScaleAt scale_at_radius)
open NonprincipalOuterMeshExponential (scaledLog scaledLogAt)
open RationalGaussianEmbedding (native)
open Products (fact)

export HarmonicLogIncrement (increment log_succ increment_properties increment_against_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scaled_log_succ_at (f : ℕ) (N Q a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] scaledLogAt f (succ N) Q a ≐ qadd (scaledLogAt f N Q a) (qmul (outerScaleAt (num f) a) (increment N Q)) :=
  (qmul_congr (.eqRefl _) (log_succ N Q hN)).eqTrans
    (GaussianRationalCoefficientScaling.qmul_add _ _ _)

/-- The shared factorial denominator times the outer scale's denominator. -/
def commonDenominatorAt (f : ℕ) (N Q : PTm n) : PTm n := succ (num f)*fact (Q*succ N)

/-- The positive common-denominator numerator at the smaller index. -/
def commonBaseAt (f : ℕ) (N Q a : PTm n) : PTm n :=
  let F := fact (Q*succ N)
  (succ (num f)*a+num f)*monus (S (Q*N) F) (S Q F)

/-- The increment numerator at the same common denominator. -/
def commonJumpAt (f : ℕ) (N Q a : PTm n) : PTm n :=
  let F := fact (Q*succ N)
  (succ (num f)*a+num f)*monus (S (Q*succ N) F) (S (Q*N) F)

theorem common_denominator_positive_at (f : ℕ) (N Q : PTm n) : Γ ⊢[PRAAx] le one (commonDenominatorAt f N Q) :=
  positive_product _ _ (Common.one_le_succ (num f)) (GammaEulerMesh.factorial_positive _)

private theorem scaled_jump_at_radius (f : ℕ) (N Q a : PTm n) :
    Γ ⊢[PRAAx] qmul (outerScaleAt (num f) a) (increment N Q) ≐
      radiusPoint (commonJumpAt f N Q a) (commonDenominatorAt f N Q) :=
  scale_at_radius (num f) a (GammaEulerMesh.factorial_positive (Q*succ N))
    (increment_at_radius N Q)

/-- Read the actual scaled consecutive-index increment at the same
denominator used for both scaled logarithms. -/
theorem scaled_log_jump_representation_at (f : ℕ) (N Q a : PTm n) :
    Γ ⊢[PRAAx] represents (qmul (outerScaleAt (num f) a) (increment N Q))
      (native (ZT.ofNat (commonJumpAt f N Q a))) (commonDenominatorAt f N Q) :=
  represents_congr (scaled_jump_at_radius f N Q a).eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl _)
    (radius_represents (commonJumpAt f N Q a) _ (common_denominator_positive_at f N Q))

/-- Both literal scaled logarithms have nonnegative real numerators at
the same denominator, with the latter numerator an exact increment. -/
theorem scaled_log_common_representations_at (f : ℕ) (N Q a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let D := commonDenominatorAt f N Q
    let A := commonBaseAt f N Q a
    let H := commonJumpAt f N Q a
    Γ ⊢[PRAAx] represents (scaledLogAt f N Q a) (native (ZT.ofNat A)) D ⋏
      represents (scaledLogAt f (succ N) Q a) (native (ZT.ofNat (A+H))) D := by
  intro D A H
  have hd := common_denominator_positive_at (Γ := Γ) f N Q
  have lo : Γ ⊢[PRAAx] scaledLogAt f N Q a ≐ radiusPoint A D :=
    scale_at_radius (num f) a (GammaEulerMesh.factorial_positive (Q*succ N))
      (HarmonicCommonScale.log_at_factorial N Q _ hN (mul_le_mul_left Q (le_succ_self N)))
  have hi : Γ ⊢[PRAAx] scaledLogAt f (succ N) Q a ≐ radiusPoint (A+H) D :=
    (scaled_log_succ_at f N Q a hN).eqTrans
      ((qadd_congr lo (scaled_jump_at_radius f N Q a)).eqTrans (radius_add_same A H D hd))
  exact .andI
    (represents_congr lo.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl D) (radius_represents A D hd))
    (represents_congr hi.eqSymm (GaussianRootAlgebra.equal_refl _) (.eqRefl D) (radius_represents (A+H) D hd))

/-- The cleared scaled log increment is at most the integral anchor
divided by the smaller summation index. -/
theorem scaled_log_increment_bound_at (f : ℕ) (N Q a : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (N*commonJumpAt f N Q a) (succ a*commonDenominatorAt f N Q) := by
  let F := fact (Q*succ N)
  let C := monus (S (Q*succ N) F) (S (Q*N) F)
  let A := succ (num f)*a+num f
  have ha : Γ ⊢[PRAAx] le A (succ (num f)*succ a) :=
    le_of_eq_add (d := one) (by dsimp only [A]; ipra_ring)
  exact le_congr (by dsimp only [commonJumpAt,A,C,F]; ipra_ring)
    (by dsimp only [commonDenominatorAt,F]; ipra_ring)
    (AnalyticNumberTheory.PhiLower.le_mul_mono ha (increment_cleared_bound N Q hQ))

def commonDenominator (N Q : PTm n) : PTm n := commonDenominatorAt 127 N Q

def commonBase (N Q a : PTm n) : PTm n := commonBaseAt 127 N Q a

def commonJump (N Q a : PTm n) : PTm n := commonJumpAt 127 N Q a

theorem scaled_log_succ (N Q a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] scaledLog (succ N) Q a ≐ qadd (scaledLog N Q a) (qmul (outerScale a) (increment N Q)) :=
  scaled_log_succ_at 127 N Q a hN

theorem common_denominator_positive (N Q : PTm n) : Γ ⊢[PRAAx] le one (commonDenominator N Q) :=
  common_denominator_positive_at 127 N Q

theorem scaled_log_jump_representation (N Q a : PTm n) :
    Γ ⊢[PRAAx] represents (qmul (outerScale a) (increment N Q))
      (native (ZT.ofNat (commonJump N Q a))) (commonDenominator N Q) :=
  scaled_log_jump_representation_at 127 N Q a

theorem scaled_log_common_representations (N Q a : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    let D := commonDenominator N Q
    let A := commonBase N Q a
    let H := commonJump N Q a
    Γ ⊢[PRAAx] represents (scaledLog N Q a) (native (ZT.ofNat A)) D ⋏
      represents (scaledLog (succ N) Q a) (native (ZT.ofNat (A+H))) D :=
  scaled_log_common_representations_at 127 N Q a hN

theorem scaled_log_increment_bound (N Q a : PTm n) (hQ : Γ ⊢[PRAAx] le one Q) :
    Γ ⊢[PRAAx] le (N*commonJump N Q a) (succ a*commonDenominator N Q) :=
  scaled_log_increment_bound_at 127 N Q a hQ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonprincipalOuterLogIncrement
