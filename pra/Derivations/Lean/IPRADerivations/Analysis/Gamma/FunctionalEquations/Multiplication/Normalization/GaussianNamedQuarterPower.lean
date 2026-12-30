import IPRADerivations.Analysis.Gamma.FunctionalEquations.Multiplication.Normalization.GaussianGaussMultiplicationHalfPower

/-! # The nonnegative fourth root of a reciprocal

The product of the exponential at log(1/m)/8 with its conjugate has
nonnegative samples even at the coarsest precision. Its value agrees
with exp(log(1/m)/4), and its square gives the existing half-power. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianNamedQuarterPower

open_ipra
open GaussianGaussMultiplicationHalfPower
open private double_reciprocal from
  IPRADerivations.Analysis.Gamma.FunctionalEquations.Multiplication.Normalization.GaussianGaussMultiplicationHalfPower
open GaussianEuclideanDistanceName (pointCN)
open GaussianGammaAdjacentCutoff (multiply_cross)
open GaussianNameArithmetic (multiplyF multiplyData)
open GaussianNameEquivalence (crossEquivalent cross_refl cross_trans cross_symm)
open GaussianRationalHorner (canonical ofGaussian)
open GaussianPositiveRealArithmetic (positive)
open RationalGaussianEmbedding (axis)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def eighthCoefficient : PTm n := ofGaussian ComplexLogarithmRemainder.oneCode (num 4*two)
def nameF : PR 2 := GaussianExponentialRealPart.squareF ratioPowerF
def data (m : PTm n) := GaussianExponentialRealPart.squareData ratioPowerF (ratioPowerData eighthCoefficient m)

ipra_subst data [eighthCoefficient]

theorem regular (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] pointCN nameF (data m) :=
  GaussianExponentialRealPart.square_regular _ _ (ratio_power_regular eighthCoefficient m hm)

theorem sample_positive (m p : PTm n) :
    Γ ⊢[PRAAx] positive (ap2 nameF p (data m)) :=
  GaussianExponentialRealPart.square_sample_positive _ _ _

theorem sample_canonical (m p : PTm n) :
    Γ ⊢[PRAAx] canonical (ap2 nameF p (data m)) :=
  GaussianNameArithmetic.multiply_canonical _ _ _ _ _

theorem nonnegative_samples (m : PTm n) : Γ ⊢[PRAAx] .all
    (canonical (ap2 nameF (var 0) (Syn.shift (data m))) ⋏
      positive (ap2 nameF (var 0) (Syn.shift (data m)))) := by
  refine .allI ?_
  simpa [Syn.shift] using Prf.andI (sample_canonical (Γ := Γ.map Fm.shift) (Syn.shift m) (var 0))
    (sample_positive (Γ := Γ.map Fm.shift) (Syn.shift m) (var 0))

private theorem real_conjugate (c m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] axis c) :
    Γ ⊢[PRAAx] crossEquivalent (GaussianNameConjugation.nameF ratioPowerF) ratioPowerF
      (ratioPowerData c m) (ratioPowerData c m) := by
  have reg := ratio_power_regular c m hm
  apply GaussianNameConjugation.equal_samples_cross _ _ _ _ (GaussianNameConjugation.regular _ _ reg) reg
  have real : Γ ⊢[PRAAx] GaussianSignedNameExponentialOrder.realSamples ratioPowerF (ratioPowerData c m) :=
    GaussianEulerVerticalRealSamples.original_exponential_real_samples exponentF
      (GaussianNameBounds.U exponentF (exponentData c m)) (exponentData c m) (exponent_real c m hc)
  let y := Syn.shift (ratioPowerData c m)
  have e := RationalGaussianEmbedding.canonical_axis_roundtrip (ap2 ratioPowerF (var 0) y)
    real.allOpen.andE₁ real.allOpen.andE₂
  exact .allI ((GaussianNameConjugation.sample_at ratioPowerF (var 0) y).eqTrans
    ((GaussianRationalConjugation.point_congr e.eqSymm).eqTrans ((GaussianRationalConjugation.point_embed _).eqTrans e)))

theorem exponential (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] crossEquivalent nameF ratioPowerF (data m) (ratioPowerData quarterCoefficient m) := by
  let x := ratioPowerData eighthCoefficient m
  have hx := ratio_power_regular eighthCoefficient m hm
  have he := real_conjugate eighthCoefficient m hm
    (GaussianPositiveExponentialTermBound.actual_positive_fraction one (num 4*two) (by ipra_le 7)).andE₁
  exact cross_trans _ _ _ _ _ _
    (multiply_cross ratioPowerF ratioPowerF (GaussianNameConjugation.nameF ratioPowerF) ratioPowerF x x x x
      hx hx (GaussianNameConjugation.regular _ _ hx) hx (cross_refl _ _ hx) he)
    (cross_trans _ _ _ _ _ _ (ratio_power_sum eighthCoefficient eighthCoefficient m hm)
      (coefficient_congr _ _ m hm (double_reciprocal (num 4) (by ipra_le 3))))

theorem square (m : PTm n) (hm : Γ ⊢[PRAAx] le one m) : Γ ⊢[PRAAx]
    crossEquivalent (multiplyF nameF nameF) GaussianGaussMultiplicationHalfPower.halfF (multiplyData nameF nameF (data m) (data m)) (halfData m) := by
  let x := ratioPowerData quarterCoefficient m
  have hx := ratio_power_regular quarterCoefficient m hm
  have hq := regular m hm
  have he := exponential m hm
  have hc := real_conjugate quarterCoefficient m hm
    (GaussianPositiveExponentialTermBound.actual_positive_fraction one (num 4) (by ipra_le 3)).andE₁
  exact multiply_cross nameF ratioPowerF nameF (GaussianNameConjugation.nameF ratioPowerF) (data m) x (data m) x
    hq hx hq (GaussianNameConjugation.regular _ _ hx) he (cross_trans _ _ _ _ _ _ he (cross_symm _ _ _ _ hc))

#print axioms regular
#print axioms sample_positive
#print axioms sample_canonical
#print axioms nonnegative_samples
#print axioms exponential
#print axioms square

end LeanProofs.IPRA.Analysis.GaussianNamedQuarterPower
