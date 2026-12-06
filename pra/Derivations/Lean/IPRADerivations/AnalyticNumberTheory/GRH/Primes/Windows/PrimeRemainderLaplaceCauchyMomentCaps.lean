import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPositiveLaplaceDisk
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveAxisBound
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! The two quantitative Cauchy coefficient estimates give precisely the
comparison table consumed by the positive finite continuation step. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLaplaceCauchyMomentCaps

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianBalancedRadiusSyntax (coefficient subst_coefficient)
open GaussianCoefficientNameBounds (bounded_radius_mono unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_congr)
open GaussianEulerIncompleteFactorialDenominator (radius_add_same radius_rescale)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open GaussianRationalDistanceOrder (distance_radius_scale norm_from_distance_same)
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalFubini (column subst_column)
open GaussianRationalHorner (positive_product qadd)
open GaussianRationalMetric (bounded distanceBounded subst_bounded subst_distanceBounded)
open GaussianRationalSyntheticDivision (qadd_congr)
open PrimeRemainderPositiveLaplaceCauchyPayment (cauchyCaps)
open PrimeRemainderPositiveLaplaceDisk (positive_moment)
open PrimeRemainderPositiveLaplaceMoments (matrix)
open RationalArgmin (rationalLE rationalLE_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def estimatesAt (weight argument : PTm 2) (j N x C d B p : PTm n) : Fm PTm n :=
  bounded (coefficient C d j) B (unit (two*j)) ⋏
    distanceBounded (column (matrix weight argument) j N x) (coefficient C d j) (unit (num 3*j)) (unit p)
ipra_subst estimatesAt

def estimates (weight argument : PTm 2) (N J x C d B p : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift J) ⟶
    estimatesAt weight argument (var 0) (Syn.shift N) (Syn.shift x) (Syn.shift C) (Syn.shift d) (Syn.shift B) (Syn.shift p))
ipra_subst estimates [Syn.shift_subst,Syn.subst_shift]

private theorem fraction_real (A D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] RationalCubeMidpoint.fraction A D ≐ fstT (radiusPoint A D) := by
  let x := RationalCubeMidpoint.fraction A D
  let y := fstT (radiusPoint A D)
  have cx : Γ ⊢[PRAAx] RationalNormalForm.wellFormed x := RationalNormalForm.normalize_well_formed _ _ hD
  have cy : Γ ⊢[PRAAx] RationalNormalForm.wellFormed y :=
    (GaussianRationalHorner.ofGaussian_canonical _ _ hD).andE₂.andE₁
  exact RationalFiniteSum.canonical_equal x y (ZT.ofNat A) (ZT.ofNat A) D D cx cy
    (RationalCubeMidpoint.fraction_represents A D hD)
    (GaussianPositiveExponentialOrder.radius_real_representation A D hD) hD hD (by apply ZT.derive; rfl)

theorem one_moment_cap (weight argument : PTm 2) (j N x C d B p : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (est : Γ ⊢[PRAAx] estimatesAt weight argument j N x C d B p) :
    Γ ⊢[PRAAx] rationalLE (fstT (column (matrix weight argument) j N x))
      (fstT (qadd (radiusPoint B (unit (two*j))) (radiusPoint (unit (num 3*j)) (unit p)))) := by
  let G := column (matrix weight argument) j N x
  let H := coefficient C d j
  let S := unit (two*j)
  let T := unit p
  let E := unit (num 3*j)
  let W := B*T+E*S
  let D := T*S
  have hs := unit_positive (Γ := Γ) (two*j)
  have ht := unit_positive (Γ := Γ) p
  have hd := positive_product _ _ ht hs
  have near : Γ ⊢[PRAAx] distanceBounded G H (E*S) D :=
    distance_radius_scale ht hs est.andE₂
  have large : Γ ⊢[PRAAx] bounded H (B*T) D :=
    bounded_radius_mono H B S (B*T) D hs hd (le_of_eq_add (d := zero) (by dsimp only [D]; ipra_ring))
      est.andE₁
  have br : Γ ⊢[PRAAx] bounded G W D :=
    GaussianRationalReciprocal.bound_congr (.eqRefl _) (add_comm _ _) (.eqRefl _)
      (norm_from_distance_same hd near large)
  have rst := (GaussianPositiveAxisBound.bounded_iff_scalar_le G W D (sum_canonical _ _ _)
    (positive_moment weight argument j N x hw ha) hd).iffMp br
  have left : Γ ⊢[PRAAx] radiusPoint B S ≐ radiusPoint (B*T) D :=
    (radius_rescale B S T hs ht).eqSymm.eqTrans (radius_congr (.eqRefl _) (mul_comm _ _))
  have right : Γ ⊢[PRAAx] radiusPoint E T ≐ radiusPoint (E*S) D := (radius_rescale E T S ht hs).eqSymm
  have budgetRead : Γ ⊢[PRAAx] qadd (radiusPoint B S) (radiusPoint E T) ≐ radiusPoint W D :=
    (qadd_congr left right).eqTrans (radius_add_same _ _ _ hd)
  exact rationalLE_congr (.eqRefl _) ((fraction_real W D hd).eqTrans (congrFst budgetRead.eqSymm)) rst

/-- The exact canonical finite moment columns satisfy the positive-step
Cauchy premise once both coefficient estimates have been verified. -/
theorem cauchy_caps_from_coefficients (weight argument : PTm 2) (N J x C d B p : PTm n)
    (hw : Γ ⊢[PRAAx] positiveTerms weight N x) (ha : Γ ⊢[PRAAx] positiveTerms argument N x)
    (h : Γ ⊢[PRAAx] estimates weight argument N J x C d B p) :
    Γ ⊢[PRAAx] cauchyCaps weight argument N J x B p := by
  refine .allI (.impI ?_)
  let Δ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift
  have ws : Δ ⊢[PRAAx] positiveTerms weight (Syn.shift N) (Syn.shift x) := by
    simpa only [Δ,Fm.shift,subst_positiveTerms,Syn.shift] using hw.shift.wk
  have as : Δ ⊢[PRAAx] positiveTerms argument (Syn.shift N) (Syn.shift x) := by
    simpa only [Δ,Fm.shift,subst_positiveTerms,Syn.shift] using ha.shift.wk
  exact one_moment_cap weight argument (var 0) (Syn.shift N) (Syn.shift x) (Syn.shift C)
    (Syn.shift d) (Syn.shift B) (Syn.shift p) ws as (h.allOpen.wk.impE Prf.hyp0)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderLaplaceCauchyMomentCaps
