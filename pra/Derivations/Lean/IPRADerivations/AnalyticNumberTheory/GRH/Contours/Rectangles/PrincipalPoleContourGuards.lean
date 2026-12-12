import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Residues.RetainedInteriorRootSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedVerticalContourClearance
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection

/-! # The fixed principal pole on the retained rectangle -/

set_option autoImplicit false
set_option maxHeartbeats 620000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleContourGuards

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Probability.Variance (ad)
open LeanProofs.IPRA.Foundations.EigenvalueBound (ad_congr)
open ComplexLogarithmRemainder (code scale re eval_re_code eval_im_code)
open GaussianRootAlgebra (equal equal_refl re_scale im_scale)
open GaussianRationalHorner (canonical represents ofGaussian_canonical ofGaussian_represents represents_rescale represents_congr)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open RationalSupMetric (denominatorOf)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RetainedHorizontalContourClearance (rootGapDenominator rootGapNumerator)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedVerticalContourClearance (realGapNumerator)
open RetainedRectangleRootSelection (crossingBit crossing_bit_iff)
open QuarticTaylorCoefficientProgram (anchor)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `s = 1` in the same centered Taylor coordinate as the returned roots. -/
def pole (J : PTm n) : PTm n := centered J one one zero zero

ipra_subst pole [subst_centered,one,PTm.subst_succ,PTm.subst_zero]

private def poleCode (J : PTm n) : PTm n := code (⟨one,one*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n)

theorem pole_canonical (J : PTm n) : Γ ⊢[PRAAx] canonical (pole J) :=
  ofGaussian_canonical (poleCode J) one (le_refl one)

theorem pole_represents (J : PTm n) :
    Γ ⊢[PRAAx] represents (pole J) (code (⟨one,one*anchor J⟩ : ZT n) (⟨zero,zero⟩ : ZT n)) one :=
  ofGaussian_represents (poleCode J) one (le_refl one)

private theorem represented_numerator_eq (c : PTm n) (a b : ZT n) (D : PTm n)
    (ha : Γ ⊢[PRAAx] RationalArithmetic.represents c a D)
    (hb : Γ ⊢[PRAAx] RationalArithmetic.represents c b D) : Γ ⊢[PRAAx] ZT.eq a b := by
  apply RationalNormalForm.positive_integer_cancel (denominatorOf c) _ _ (RationalNormalForm.denominator_positive c)
  ipra_lc [RationalArithmetic.represents] ZT.toZ_eq ha - ZT.toZ_eq hb

private theorem raw_coordinates (J : PTm n) :
    let p := pole J
    let D := rawDen p
    Γ ⊢[PRAAx] equal (rawGaussian p) (scale D (poleCode J)) := by
  intro p D
  have raw := raw_represents (Γ := Γ) p
  have scaled : Γ ⊢[PRAAx] represents p (scale D (poleCode J)) D :=
    represents_congr (.eqRefl _) (equal_refl _) (one_mul D)
      (represents_rescale p (poleCode J) one D (pole_represents J))
  exact .andI (represented_numerator_eq _ _ _ D raw.andE₁ scaled.andE₁)
    (represented_numerator_eq _ _ _ D raw.andE₂ scaled.andE₂)

/-- The raw real coordinate of the pole reads as exactly one. -/
theorem pole_raw_real (J : PTm n) :
    Γ ⊢[PRAAx] realPositive J (pole J) ≐ rawDen (pole J)+realNegative (pole J) := by
  have h := ZT.toZ_eq (raw_coordinates (Γ := Γ) J).andE₁
  rw [re_scale,poleCode,eval_re_code] at h
  ipra_lc [realPositive,realNegative,ZT.toZ] h

/-- The pole has zero imaginary coordinate at every report anchor. -/
theorem pole_raw_imag (J : PTm n) : Γ ⊢[PRAAx] imagPositive (pole J) ≐ imagNegative (pole J) := by
  have h := ZT.toZ_eq (raw_coordinates (Γ := Γ) J).andE₂
  rw [im_scale,poleCode,eval_im_code] at h
  ipra_lc [imagPositive,imagNegative,ZT.toZ] h

private theorem ad_add_right (a b : PTm n) : Γ ⊢[PRAAx] ad a (a+b) ≐ b :=
  (congrAdd (monus_add a b) (add_monus' b a)).eqTrans (zero_add b)

private theorem ad_add_left (a b : PTm n) : Γ ⊢[PRAAx] ad (a+b) a ≐ b :=
  (congrAdd (add_monus' b a) (monus_add a b)).eqTrans (add_zero b)

/-- At either horizontal height, the exact cleared gap is the
absolute height numerator times the actual raw denominator. -/
theorem pole_height_gaps (J S U : PTm n) :
    let p := pole J
    Γ ⊢[PRAAx] (rootGapNumerator S U zero p ≐ rawDen p*U) ⋏
      (rootGapNumerator S zero U p ≐ rawDen p*U) := by
  intro p
  let D := rawDen p
  let A := S*imagPositive p
  let B := D*U
  have same : Γ ⊢[PRAAx] S*imagNegative p ≐ A := congrMul (.eqRefl S) (pole_raw_imag J).eqSymm
  have e : Γ ⊢[PRAAx] D*zero+S*imagNegative p ≐ A :=
    (congrAdd (mul_zero D) same).eqTrans (zero_add A)
  have f : Γ ⊢[PRAAx] D*zero+A ≐ A := (congrAdd (mul_zero D) (.eqRefl A)).eqTrans (zero_add A)
  have g : Γ ⊢[PRAAx] B+S*imagNegative p ≐ A+B :=
    (congrAdd (.eqRefl B) same).eqTrans (add_comm _ _)
  exact .andI ((ad_congr g f).eqTrans (ad_add_left A B))
    ((ad_congr e (add_comm B A)).eqTrans (ad_add_right A B))

/-- To the left of one, the exact real gap is the cleared difference
between the mesh unit and the chosen abscissa. -/
theorem pole_real_gap (J X S : PTm n) (h : Γ ⊢[PRAAx] le X S) :
    Γ ⊢[PRAAx] realGapNumerator J X S (pole J) ≐ rawDen (pole J)*monus S X := by
  let p := pole J
  let D := rawDen p
  let g := re (rawGaussian p)
  let A := D*X+S*g.neg
  let B := D*(S*anchor J)+S*g.pos
  let M := monus S X
  have coord := natEq (pole_raw_real (Γ := Γ) J)
  have split := natEq (eq_add_of_le h)
  have gap : Γ ⊢[PRAAx] B ≐ A+D*M := by
    dsimp only [realPositive,realNegative] at coord
    ipra_lc [A,B,g,M,p,D] (Groth.ι (IPRA.Q.mk Γ S))*coord+(Groth.ι (IPRA.Q.mk Γ D))*split
  exact (ad_congr (.eqRefl A) gap).eqTrans (ad_add_right A (D*M))

/-- The two horizontal clearance tests for the fixed pole. -/
theorem pole_height_clearances (J S U E : PTm n) (hU : Γ ⊢[PRAAx] le S U) (hE : Γ ⊢[PRAAx] le one E) :
    let p := pole J
    Γ ⊢[PRAAx] le (one*rootGapDenominator S p) (E*rootGapNumerator S U zero p) ⋏
      le (one*rootGapDenominator S p) (E*rootGapNumerator S zero U p) := by
  intro p
  have read := pole_height_gaps (Γ := Γ) J S U
  exact .andI (by ipra_le! with [hU, hE, read.andE₁] using [rootGapDenominator])
    (by ipra_le! with [hU, hE, read.andE₂] using [rootGapDenominator])

/-- Every left abscissa at most `1/2` clears this pole at any safety
radius at most `1/2`, in the original native guard schema. -/
theorem pole_real_clearance (J X S E : PTm n) (hX : Γ ⊢[PRAAx] le (two*X) S)
    (hE : Γ ⊢[PRAAx] le two E) :
    Γ ⊢[PRAAx] le (one*rootGapDenominator S (pole J)) (E*realGapNumerator J X S (pole J)) := by
  have x_le : Γ ⊢[PRAAx] le X S := by ipra_le! with [hX]
  have whole : Γ ⊢[PRAAx] S ≐ X+monus S X := eq_add_of_le x_le
  have small : Γ ⊢[PRAAx] le X (monus S X) :=
    le_of_add_le_add_right (c := X) (by ipra_le! with [hX, whole])
  ipra_le! with [whole, small, hE, pole_real_gap J X S x_le] using [rootGapDenominator]

/-- The fixed pole contributes an actual occurrence to the residue mask
whenever the retained left abscissa is at most one. -/
theorem pole_crosses (J S X U : PTm n) (hX : Γ ⊢[PRAAx] le X S) :
    Γ ⊢[PRAAx] crossingBit J S X U (pole J) ≐ one := by
  let p := pole J
  have hx := pole_raw_real (Γ := Γ) J
  have hy := pole_raw_imag (Γ := Γ) J
  apply (crossing_bit_iff J S X U p).iffMpr
  change Γ ⊢[PRAAx] le (X*rawDen p+S*realNegative p) (S*realPositive J p) ⋏
    le (realPositive J p) (two*rawDen p+realNegative p) ⋏
    le (S*imagNegative p) (U*rawDen p+S*imagPositive p) ⋏
    le (S*imagPositive p) (U*rawDen p+S*imagNegative p)
  exact .andI (by ipra_le! with [hX, hx]) (.andI (by ipra_le! with [hx])
    (.andI (by ipra_le! with [hy]) (by ipra_le! with [hy])))

/-- The fixed pole never lies on the retained rectangle's right edge. -/
theorem pole_right_ne (J : PTm n) :
    Γ ⊢[PRAAx] neg (realPositive J (pole J) ≐ two*rawDen (pole J)+realNegative (pole J)) := by
  let p := pole J
  let A := realPositive J p
  let C := two*rawDen p+realNegative p
  have strict : Γ ⊢[PRAAx] lt A C := by ipra_le! with [pole_raw_real (Γ := Γ) J, raw_den_positive p] using [A, C]
  apply Prf.impI
  exact lt_irrefl C _ (lt_congr (Prf.hyp0 : (A ≐ C) :: Γ ⊢[PRAAx] A ≐ C) (.eqRefl _) strict.wk)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleContourGuards
