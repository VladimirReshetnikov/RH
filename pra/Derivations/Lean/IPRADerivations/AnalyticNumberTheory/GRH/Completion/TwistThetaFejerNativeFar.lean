import IPRADerivations.Core.BinderTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Analysis.Trigonometry.Cyclic.Chords.GaussianCyclicRootChord
import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.GaussianRationalFejerKernel
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterAdditivePrefixCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Characters.Phases.CharacterRootComplement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaMachinFourierPhase

/-! The Fejér kernel on the original sampled additive phases is positive,
and its mass away from the period seam is `O(1/M)` at a paid clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerNativeFar

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterAdditivePrefixCancellation (prefixSum prefix_apart_bound)
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootComplement (complementProductBudget complement_separation)
open CharacterRootObservation (rootSample subst_rootSample)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianCyclicRootChord (denominator denominator_positive reserve root_minus_one_proportional_margin)
open GaussianEuclideanDistanceName (fraction)
open GaussianNamedDifference (difference_distance)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalFejerKernel (normalizedSquare normalized_square_nonnegative normalized_square_bound)
open GaussianRationalHorner (positive_product)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalLowerOrder (lower_mono)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (qone)
open GaussianRationalSyntheticDivision (qsub_congr)
open RationalArgmin (rationalLE)
open TwistThetaMachinFourierPhase (machin_gamma_root_distance)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def nativeKernel (p P M r : PTm n) : PTm n := normalizedSquare (prefixSum p P r M) M

theorem native_kernel_nonnegative (p P M r : PTm n) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] rationalLE (fraction zero one) (nativeKernel p P M r) :=
  normalized_square_nonnegative (prefixSum p P r M) M hM

/-- A physical angular separation persists at the Machin clock used by
all original character sums. -/
theorem native_chord (p s P r B x y : PTm n)
    (h : Γ ⊢[PRAAx] GaussianArctangentDivisionAngles.source r P)
    (hr : Γ ⊢[PRAAx] le one r) (hB : Γ ⊢[PRAAx] le one B)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (fine : Γ ⊢[PRAAx] le (reserve P) (unit s))
    (pay : Γ ⊢[PRAAx] le ((two*denominator P)*(one+pw (num 3) (num 8)*two)) ((two*r)*unit s))
    (far : Γ ⊢[PRAAx] le (two*denominator P) ((two*r)*B)) :
    Γ ⊢[PRAAx] lower (qsub (rootSample p P r) qone) one B := by
  let a := rootSample p P r
  let b := GaussianCyclicExponentialRoots.sample s r P y
  let D := denominator P
  let C : PTm n := one+pw (num 3) (num 8)*two
  let U := unit s
  let A := two*r
  have posD := denominator_positive (Γ := Γ) P h.andE₁
  have posU := unit_positive (Γ := Γ) s
  have hrP : Γ ⊢[PRAAx] le r P := le_trans (by ipra_le 𝔞 r) h.andE₂
  have shifted : Γ ⊢[PRAAx] distanceBounded (qsub a qone) (qsub b qone) C U :=
    distance_congr (.eqRefl _) (.eqRefl _) (add_zero C) (.eqRefl _)
      (difference_distance a b qone qone C zero U posU (machin_gamma_root_distance p s P r x y h.andE₁ hrP hp)
        (distance_refl_zero qone U posU))
  have lowerB := root_minus_one_proportional_margin s r P y h hr fine
  have half := GaussianCyclicExponentialSamples.lower_under_half_error _ _ A D C U posD posU lowerB shifted pay
  exact lower_mono _ A (two*D) one B (positive_product _ _ Common.one_le_two posD) hB
    (le_congr (one_mul _).eqSymm (.eqRefl _) far) half

private theorem native_kernel_of_chord (p s P M r B : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hrP : Γ ⊢[PRAAx] lt r P)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p)
    (funded : Γ ⊢[PRAAx] le (M*cyclicProductBudget) (unit s))
    (chord : Γ ⊢[PRAAx] lower (qsub (rootSample p P r) qone) one B) :
    Γ ⊢[PRAAx] rationalLE (nativeKernel p P M r)
      (fraction (((pw (num 3) (num 8)+two)*B)*((pw (num 3) (num 8)+two)*B)) M) := by
  let A := (pw (num 3) (num 8)+two)*B
  have small := (Division.div_mod_of_lt (Common.pos_of_one_le hP) hrP).andE₂
  have rootEq := congrInst3 (rootSample (var 0) (var 1) (var 2)) (.eqRefl p) (.eqRefl P) small
  simp only [inst3, subst_rootSample, Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at rootEq
  have apart := lower_congr (qsub_congr rootEq.eqSymm (.eqRefl _)) (.eqRefl _) (.eqRefl _)
    chord
  have size := prefix_apart_bound p P r M s B hP hB hp funded apart
  have normalize : Γ ⊢[PRAAx] fraction (A*A) (M*(one*one)) ≐ fraction (A*A) M := by
    ipra_congr (fraction (var 0) (var 1) : PTm 2) with [.eqRefl _, by ipra_ring]
  exact RationalArgmin.rationalLE_congr (.eqRefl _) normalize
    (normalized_square_bound (prefixSum p P r M) M A one hM (le_refl one) size)

/-- The original sampled kernel has uniformly small far weights on the
first half of the grid. The angular margin `B` can stay fixed while the
number of modes and grid resolution increase. -/
theorem native_kernel_far (p s P M r B x y : PTm n)
    (h : Γ ⊢[PRAAx] GaussianArctangentDivisionAngles.source r P)
    (hr : Γ ⊢[PRAAx] le one r) (hrP : Γ ⊢[PRAAx] lt r P)
    (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (fine : Γ ⊢[PRAAx] le (reserve P) (unit s))
    (pay : Γ ⊢[PRAAx] le ((two*denominator P)*(one+pw (num 3) (num 8)*two)) ((two*r)*unit s))
    (funded : Γ ⊢[PRAAx] le (M*cyclicProductBudget) (unit s))
    (far : Γ ⊢[PRAAx] le (two*denominator P) ((two*r)*B)) :
    Γ ⊢[PRAAx] rationalLE (nativeKernel p P M r)
      (fraction (((pw (num 3) (num 8)+two)*B)*((pw (num 3) (num 8)+two)*B)) M) :=
  native_kernel_of_chord p s P M r B h.andE₁ hrP hB hM hp funded (native_chord p s P r B x y h hr hB hp fine pay far)

/-- The reflected side of the grid uses the existing complementary root
product estimate to reach the same inverse-mode bound. -/
theorem native_kernel_far_complement (p s P M r B x y : PTm n)
    (h : Γ ⊢[PRAAx] GaussianArctangentDivisionAngles.source (monus P r) P)
    (hrP : Γ ⊢[PRAAx] lt r P) (hB : Γ ⊢[PRAAx] le one B) (hM : Γ ⊢[PRAAx] le one M)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (fine : Γ ⊢[PRAAx] le (reserve P) (unit s))
    (pay : Γ ⊢[PRAAx] le ((two*denominator P)*(one+pw (num 3) (num 8)*two)) ((two*monus P r)*unit s))
    (complement : Γ ⊢[PRAAx] le ((two*B)*complementProductBudget) (unit s))
    (funded : Γ ⊢[PRAAx] le (M*cyclicProductBudget) (unit s))
    (far : Γ ⊢[PRAAx] le (two*denominator P) ((two*monus P r)*B)) :
    let C := (two*B)*pw (num 3) (num 8)
    Γ ⊢[PRAAx] rationalLE (nativeKernel p P M r)
      (fraction (((pw (num 3) (num 8)+two)*C)*((pw (num 3) (num 8)+two)*C)) M) := by
  intro C
  have hR : Γ ⊢[PRAAx] le one (pw (num 3) (num 8)) := GaussianFactorBudget.power_positive _ _ (Common.one_le_succ two)
  have hC : Γ ⊢[PRAAx] le one C := positive_product _ _ (positive_product _ _ Common.one_le_two hB) hR
  have opposite := native_chord p s P (monus P r) B x y h (Common.one_le_monus_of_lt r P hrP) hB hp fine pay far
  have chord := complement_separation p P r s B h.andE₁ (le_of_lt hrP) hp hB opposite complement
  exact native_kernel_of_chord p s P M r C h.andE₁ hrP hC hM hp funded chord

#print axioms native_kernel_far_complement
#print axioms native_kernel_far

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerNativeFar
