import IPRADerivations.AnalyticNumberTheory.GRH.Euler.Reciprocal.NonrealEulerRationalFactor
import IPRADerivations.Analysis.RationalArithmetic.Scaling.GaussianRationalNaturalScale

/-! Apply the disk product with ordinary rational factor constructors. -/

set_option autoImplicit false
set_option maxHeartbeats 500000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerLocalFactors

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.PhiLower (le_mul_mono)
open LeanProofs.IPRA.Probability.Variance (ad)
open ComplexLogarithmRemainder (mul normSq normSq_scale scale oneCode re)
open GaussianRootAlgebra (equal_refl equal_of_values re_sub im_sub re_scale im_scale re_one im_one)
open GaussianRationalHorner
  (ofGaussian ofGaussian_represents ofGaussian_canonical canonical_unique qmul qmul_represents
    positive_product represents represents_congr)
open GaussianRationalMetric (bounded qsub qsub_canonical qsub_represents)
open GaussianRationalReciprocal (qone qone_represents_scaled bound_congr)
open GaussianRationalSyntheticDivision (rescale_to qsub_congr qmul_congr)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalNaturalScale (natural_product_value)
open GaussianIntegerFractionPowers (fraction_multiply)
open NonrealEulerGaussianDiskFactor (firstCode secondCode)
open NonrealEulerRationalFactor (principal original square rational_factor_bound)
open NonrealEulerCenterPayment (eulerCombination)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-- The ordinary factor 1-(T/D)z used at a positive real prime weight. -/
def factor (T D z : PTm n) : PTm n := qsub qone (qmul (ofGaussian (scale T oneCode) D) z)

private theorem original_at (T V L a : PTm n)
    (hD : Γ ⊢[PRAAx] le one (T+V)) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] factor T (T+V) (ofGaussian a L) ≐ original T V L a := by
  let E := (T+V)*L
  let u := qmul (ofGaussian (scale T oneCode) (T+V)) (ofGaussian a L)
  have hE : Γ ⊢[PRAAx] le one E := positive_product _ _ hD hL
  have rep : Γ ⊢[PRAAx] represents u (scale T a) E :=
    represents_congr (.eqRefl _) (natural_product_value T a) (.eqRefl _)
      (qmul_represents _ _ _ _ _ _ hD hL (ofGaussian_represents _ _ hD) (ofGaussian_represents _ _ hL))
  exact canonical_unique _ _ (firstCode T V L a) E (qsub_canonical _ _) (ofGaussian_canonical _ _ hE)
    hE (qsub_represents _ _ _ _ _ hE (qone_represents_scaled E) rep) (ofGaussian_represents _ _ hE)

private theorem square_at (T V L a : PTm n)
    (hD : Γ ⊢[PRAAx] le one (T+V)) (hL : Γ ⊢[PRAAx] le one L) :
    Γ ⊢[PRAAx] factor T (T+V) (qmul (ofGaussian a L) (ofGaussian a L)) ≐ square T V L a :=
  (qsub_congr (.eqRefl _) (qmul_congr (.eqRefl _) (fraction_multiply a a L L hL hL))).eqTrans
    (original_at T V (L*L) (mul a a) hD (positive_product _ _ hL hL))

private theorem principal_at (T V : PTm n) (hD : Γ ⊢[PRAAx] le one (T+V)) :
    Γ ⊢[PRAAx] factor T (T+V) qone ≐ principal T V := by
  let D := T+V
  let r := ofGaussian (scale T oneCode) D
  have difference : Γ ⊢[PRAAx] qsub qone r ≐ principal T V := by
    refine canonical_unique _ _ (scale V oneCode) D (qsub_canonical _ _)
      (ofGaussian_canonical _ _ hD) hD ?_ (ofGaussian_represents _ _ hD)
    refine represents_congr (.eqRefl _) ?_ (.eqRefl _)
      (qsub_represents qone r _ _ D hD (qone_represents_scaled D) (ofGaussian_represents _ _ hD))
    apply equal_of_values
    · simp only [D,re_sub,re_scale,re_one,Q.mk_add,map_add]
      ring
    · simp only [im_sub,im_scale,im_one]
      ring
  exact (qsub_congr (.eqRefl _) (qmul_one_right r (ofGaussian_canonical _ _ hD))).eqTrans difference

private def upperCoordinate (L a : PTm n) : PTm n := monus (L+(re a).pos) (re a).neg
private def lowerCoordinate (L a : PTm n) : PTm n := monus (L+(re a).neg) (re a).pos

private theorem coord_data (L a : PTm n) (h : Γ ⊢[PRAAx] le (normSq a) (L*L)) :
    Γ ⊢[PRAAx] (upperCoordinate L a + lowerCoordinate L a ≐ two*L) ⋏
      ZT.eq (re (scale two a)) (ZT.ofNat (upperCoordinate L a)-ZT.ofNat (lowerCoordinate L a)) := by
  let p := (re a).pos
  let q := (re a).neg
  let U := upperCoordinate L a
  let W := lowerCoordinate L a
  have abs : Γ ⊢[PRAAx] le (ad p q) L := Common.le_of_sq_le
    (le_trans (le_add_right _ _) h)
  have pq : Γ ⊢[PRAAx] le (monus p q) L := le_trans (le_add_right _ _) abs
  have qp : Γ ⊢[PRAAx] le (monus q p) L := le_trans (le_add_left _ _) abs
  have lower : Γ ⊢[PRAAx] le p (L+q) :=
    le_trans (Common.le_add_monus p q)
      (le_congr (.eqRefl _) (add_comm q L) (add_le_add_left q pq))
  have upper : Γ ⊢[PRAAx] le q (L+p) :=
    le_trans (Common.le_add_monus q p)
      (le_congr (.eqRefl _) (add_comm p L) (add_le_add_left p qp))
  have hU : Γ ⊢[PRAAx] L+p ≐ q+U := eq_add_of_le upper
  have hW : Γ ⊢[PRAAx] L+q ≐ p+W := eq_add_of_le lower
  refine .andI ?_ ?_
  · have u := natEq hU
    have w := natEq hW
    ipra_lc -u-w
  · apply ZT.derive
    have u := natEq hU
    have w := natEq hW
    simp only [re_scale,ZT.toZ_sub,ZT.toZ_ofNat]
    rw [toZ_def (re a)]
    change 𝔞(two)*(𝔞(p)-𝔞(q)) = 𝔞(U)-𝔞(W)
    ipra_simps
    linear_combination u-w

/-- For a Gaussian input z of norm at most one, the ordinary rational
factors 1-r, 1-rz, and 1-rz² satisfy the local Euler product bound.
No representation of the real coordinate is required as input. -/
theorem local_factors_bound (T V L a : PTm n)
    (hD : Γ ⊢[PRAAx] le one (T+V)) (hL : Γ ⊢[PRAAx] le one L)
    (hNorm : Γ ⊢[PRAAx] le (normSq a) (L*L)) :
    let z := ofGaussian a L
    Γ ⊢[PRAAx] bounded
      (eulerCombination (factor T (T+V) qone) (factor T (T+V) z) (factor T (T+V) (qmul z z))) one one := by
  let U := upperCoordinate L a
  let W := lowerCoordinate L a
  let M := U+W
  let b := scale two a
  let z := ofGaussian a L
  let g := ofGaussian b M
  have coords := coord_data L a hNorm
  have ho : Γ ⊢[PRAAx] le one (two : PTm n) := Common.one_le_succ one
  have hM : Γ ⊢[PRAAx] le one M :=
    le_congr (.eqRefl _) coords.andE₁.eqSymm (positive_product two L ho hL)
  have align : Γ ⊢[PRAAx] (two*two)*(L*L) ≐ M*M :=
    (by ipra_ring : Γ ⊢[PRAAx] (two*two)*(L*L) ≐ (two*L)*(two*L)).eqTrans
      (congrMul coords.andE₁.eqSymm coords.andE₁.eqSymm)
  have hSmall : Γ ⊢[PRAAx] le (normSq b) (M*M) :=
    le_congr (normSq_scale two a).eqSymm align (le_mul_mono (le_refl (two*two)) hNorm)
  have bound := rational_factor_bound T V U W b hD hM coords.andE₂ hSmall
  have gz : Γ ⊢[PRAAx] g ≐ z :=
    canonical_unique _ _ b M (ofGaussian_canonical _ _ hM) (ofGaussian_canonical _ _ hL) hM
      (ofGaussian_represents _ _ hM)
      (rescale_to z a L two M (ofGaussian_represents _ _ hL) ((mul_comm L two).eqTrans coords.andE₁.eqSymm))
  have pr := (principal_at T V hD).eqSymm
  have zz := (original_at T V M b hD hM).eqSymm.eqTrans
    (qsub_congr (.eqRefl _) (qmul_congr (.eqRefl _) gz))
  have sq := (square_at T V M b hD hM).eqSymm.eqTrans
    (qsub_congr (.eqRefl _) (qmul_congr (.eqRefl _) (qmul_congr gz gz)))
  exact bound_congr
    (qmul_congr (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) pr)
      (qmul_congr (congrAp2 GaussianRationalReciprocal.powerF (.eqRefl _) zz) sq))
    (.eqRefl _) (.eqRefl _) bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NonrealEulerLocalFactors
