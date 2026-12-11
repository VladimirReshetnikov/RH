import IPRADerivations.Core.LogicTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaFejerNativeFar

/-! A single inverse-mode bound holds away from either end of the
period grid, with a margin independent of the grid size. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCyclicSupport

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterCyclicRootMultiplication (cyclicProductBudget)
open CharacterRootComplement (complementProductBudget)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianCyclicRootChord (denominator phaseDenominator denominator_positive reserve)
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalHorner (positive_product)
open GaussianRationalMetric (comparison_of_cleared)
open RationalArgmin (rationalLE)
open TwistThetaFejerNativeFar (nativeKernel native_kernel_far native_kernel_far_complement)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk _ t)

def farWeightNumerator (H : PTm n) : PTm n :=
  let t := pw (num 3) (num 8)
  let A := (t+two)*((two*denominator H)*t)
  A*A
ipra_subst farWeightNumerator [denominator, phaseDenominator, GaussianCyclicExponentialSamples.sampleBound]

private theorem angular_margin (P H r : PTm n) (hr : Γ ⊢[PRAAx] le P (r*H)) :
    Γ ⊢[PRAAx] le (two*denominator P) ((two*r)*denominator H) := by
  unfold denominator phaseDenominator
  ipra_le (8*𝔞 (GaussianCyclicExponentialSamples.sampleBound (two : PTm n)))*sl hr

private theorem chord_clock (P r s : PTm n) (hr : Γ ⊢[PRAAx] le one r)
    (h : Γ ⊢[PRAAx] le ((two*denominator P)*(one+pw (num 3) (num 8)*two)) (unit s)) :
    Γ ⊢[PRAAx] le ((two*denominator P)*(one+pw (num 3) (num 8)*two)) ((two*r)*unit s) :=
  le_trans h (le_congr (one_mul _ ) (.eqRefl _) (mul_le_mul_right (unit s) (Common.one_le_two_mul r hr)))

/-- The grid hole of relative width `1/H` around either endpoint is
enough to use the same fixed angular margin on both halves. -/
theorem cyclic_kernel_far (p s P M r H x y : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hM : Γ ⊢[PRAAx] le one M) (hH : Γ ⊢[PRAAx] le one H)
    (hr : Γ ⊢[PRAAx] lt r P) (left : Γ ⊢[PRAAx] le P (r*H)) (right : Γ ⊢[PRAAx] le P ((monus P r)*H))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor s) p) (fine : Γ ⊢[PRAAx] le (reserve P) (unit s))
    (chord : Γ ⊢[PRAAx] le ((two*denominator P)*(one+pw (num 3) (num 8)*two)) (unit s))
    (complement : Γ ⊢[PRAAx] le ((two*denominator H)*complementProductBudget) (unit s))
    (funded : Γ ⊢[PRAAx] le (M*cyclicProductBudget) (unit s)) :
    Γ ⊢[PRAAx] rationalLE (nativeKernel p P M r) (fraction (farWeightNumerator H) M) := by
  let B := denominator H
  let o := monus P r
  let R : PTm n := pw (num 3) (num 8)
  let K := (R+two)*B
  let L := (R+two)*((two*B)*R)
  ipra_rcases le_total (two*r) P as before | after with [hP, hM, hH, hr, left, right, hp, fine, chord, complement, funded]
  · have hB := denominator_positive (m := H) hH
    have positive := OrderTactics.one_le_of_mul_left (le_trans hP left)
    have near := native_kernel_far p s P M r B x y (.andI hP before) positive hr hB hM hp fine
      (chord_clock P r s positive chord) funded (angular_margin P H r left)
    let Δ := le (two*r) P :: Γ
    have Rpos : Δ ⊢[PRAAx] le one R := GaussianFactorBudget.power_positive _ _ (Common.one_le_succ two)
    have widen : Δ ⊢[PRAAx] le K L := by
      unfold K L
      have lift := mul_le_mul_right (R+two) (mul_le_mul_left B (positive_product _ _ Common.one_le_two Rpos))
      exact le_congr (by ipra_ring) (by ipra_ring) lift
    have order := comparison_of_cleared (fraction (K*K) M) (fraction (L*L) M) (K*K) (L*L) M M hM hM
      (fraction_represents _ _ hM) (fraction_represents _ _ hM) (le_congr (.eqRefl _) (mul_comm M (L*L)) (mul_le_mul_left M (Common.mul_le_mul widen widen)))
    exact RationalArgmin.transitive near order
  · have balance := eq_add_of_le (le_of_lt hr)
    let Δ := le P (two*r) :: Γ
    have half : Δ ⊢[PRAAx] le (two*o) P := by
      unfold o
      ipra_le sl after with 2*natEq balance
    have positive := OrderTactics.one_le_of_mul_left (le_trans hP right)
    exact native_kernel_far_complement p s P M r B x y (.andI hP half) hr (denominator_positive H hH) hM hp fine
      (chord_clock P o s positive chord) complement funded (angular_margin P H o right)

#print axioms cyclic_kernel_far

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaFejerCyclicSupport
