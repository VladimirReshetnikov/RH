import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripExponentialSchedule

/-! # Real coordinate of the finite strip exponent -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripExponentCoordinates

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalHorner (ofGaussian ofGaussian_represents qmul_represents scalar_congr positive_product)
open GaussianPositiveRealArithmetic (numerator natural_representation)
open RationalSupMetric (denominatorOf)
open RationalRepresentations (represents_add represents_multiply)
open TwistThetaStripDampedPolynomial (slope damping exponent)
open TwistThetaStripNormalizationSchedule (dampingDenominator damping_denominator_positive slopeIndex)
open ComplexLogarithmRemainder (code)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def node (A : PTm n) (B : ZT n) (D : PTm n) : PTm n :=
  ofGaussian (code (ZT.ofNat A) B) D

def slopeNumerator (S k p : PTm n) : PTm n :=
  two*slopeIndex S k*numerator (CountedDiskDyadicLog.logTwo p)

def slopeDenominator (p : PTm n) : PTm n :=
  num 3*denominatorOf (CountedDiskDyadicLog.logTwo p)

theorem slope_denominator_positive (p : PTm n) :
    Γ ⊢[PRAAx] le one (slopeDenominator p) := by
  unfold slopeDenominator
  ipra_pos with [RationalArgmin.denominator_positive (Γ := Γ) (CountedDiskDyadicLog.logTwo p)]

private theorem slope_represents (S k p : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalHorner.represents
      (slope S k p) (RationalGaussianEmbedding.native (ZT.ofNat (slopeNumerator S k p))) (slopeDenominator p) := by
  apply RationalGaussianEmbedding.embed_from_representation
  apply scalar_congr (.eqRefl _) _ (.eqRefl _) (represents_multiply _ _ _ _ _ _
    (fraction_represents (two*slopeIndex S k) (num 3) (by ipra_pos))
    (natural_representation _ (CountedDiskDyadicLog.logTwo_sign p)))
  apply ZT.derive
  simp [slopeNumerator, ZT.toZ_ofNat, ZT.toZ_mul, Q.mk_mul, map_mul]

private theorem damping_represents (h : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalHorner.represents
      (damping h) (RationalGaussianEmbedding.native (ZT.ofNat one)) (dampingDenominator h) :=
  RationalGaussianEmbedding.embed_from_representation _ _ _
    (fraction_represents _ _ (damping_denominator_positive h))

def realNumerator (S k h p A : PTm n) (B : ZT n) (D : PTm n) : ZT n :=
  (ZT.ofNat (A*A)-B*B)*ZT.ofNat (slopeDenominator p*D)+
    ZT.ofNat (slopeNumerator S k p*A*(dampingDenominator h*D*D))

def realDenominator (h p D : PTm n) : PTm n :=
  dampingDenominator h*D*D*(slopeDenominator p*D)

/-- The displayed denominator is shared by the two actual products in the
stored exponent. The imaginary coordinate is a signed integer numerator. -/
theorem real_exponent_represents (S k h p A : PTm n) (B : ZT n) (D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (exponent S k h p (node A B D)))
      (realNumerator S k h p A B D) (realDenominator h p D) := by
  let z := node A B D
  let a := code (ZT.ofNat A) B
  have hC := damping_denominator_positive (Γ := Γ) h
  have zr : Γ ⊢[PRAAx] GaussianRationalHorner.represents z a D := ofGaussian_represents _ _ hD
  have az := qmul_represents _ _ _ _ _ _ hC hD (damping_represents h) zr
  have azz := qmul_represents _ _ _ _ _ _ (positive_product _ _ hC hD) hD az zr
  have dz := qmul_represents _ _ _ _ _ _ (slope_denominator_positive p) hD (slope_represents S k p) zr
  have sum := represents_add _ _ _ _ _ _ azz.andE₁ dz.andE₁
  apply scalar_congr (RationalGaussianRealPart.real_add _ _).eqSymm _ (.eqRefl _) sum
  apply ZT.derive
  simp [realNumerator, a, ComplexLogarithmRemainder.eval_re_code, ComplexLogarithmRemainder.eval_im_code,
    GaussianRootAlgebra.re_mul, GaussianRootAlgebra.im_mul, RationalGaussianEmbedding.native,
    ZT.toZ_ofNat, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, Q.mk_mul, map_mul]

theorem real_denominator_positive (h p D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (realDenominator h p D) := by
  unfold realDenominator
  ipra_pos with [hD, damping_denominator_positive (Γ := Γ) h, slope_denominator_positive (Γ := Γ) p]

open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_sq)
open GaussianRationalSyntheticBounds (natCode natCode_represents)

theorem left_exponent_nonpositive (S k h p : PTm n) (B : ZT n) (D : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] RationalArgmin.rationalLE (fstT (exponent S k h p (node zero B D))) (natCode zero) := by
  apply RationalArithmetic.order_of_representations _ _ _ _ _ _
    (real_exponent_represents S k h p zero B D hD) (natCode_represents zero)
    (real_denominator_positive h p D hD) (le_refl one)
  apply zle_of_toZ (zabs B*zabs B*(slopeDenominator p*D))
  simp [realNumerator, ZT.toZ_ofNat, ZT.toZ_add, ZT.toZ_sub, ZT.toZ_mul, Q.mk_mul, map_mul]
  have sq := zabs_sq (Γ := Γ) B
  simp [zabs, LeanProofs.IPRA.Probability.Variance.ad, Q.mk_mul, map_mul] at sq
  rw [sq]
  ring

#print axioms real_exponent_represents
#print axioms left_exponent_nonpositive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaStripExponentCoordinates
