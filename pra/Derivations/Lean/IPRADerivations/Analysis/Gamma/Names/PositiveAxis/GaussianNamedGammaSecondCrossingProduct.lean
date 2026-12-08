import IPRADerivations.Analysis.Gamma.Names.Continuation.GaussianNamedGammaBackwardIdentification
import IPRADerivations.Analysis.Gamma.Names.PositiveAxis.GaussianNamedGammaFirstCrossing
import IPRADerivations.Analysis.Names.GoldenRatio.GaussianNamedGoldenRatioProduct
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# The second Gamma crossing reduces to a named product

At a certified positive real name z with z−1 apart from zero, multiply
the crossing by the actual name z−1. The backward and forward Gamma
recurrences identify the products with Gamma(z) and z(z−1) Gamma(z).
Explicit reciprocal certificates justify cancellation in both directions.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedGammaSecondCrossingProduct

open_ipra
open GaussianNamedGammaBackwardShift (minusOneF minusOneData)
open GaussianEulerNamedShiftInput (shiftF shiftData)
open GaussianNamedGoldenRatioProduct (equation productF productData)
open GaussianNamedGammaFirstCrossing (positive_gamma_apart inverseClock)
open GaussianSignedNameExponentialOrder (realSamples)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent)
open GaussianEuclideanDistanceName (pointCN)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def source (f : PR 2) (x A a : PTm n) : Fm PTm n :=
  GaussianNamedGammaBackwardShift.source f x A a ⋏ realSamples f x

abbrev lowerF (f : PR 2) : PR 2 := GaussianNamedGammaBackwardShift.nameF f
abbrev upperF (f : PR 2) : PR 2 := GaussianNamedGamma.nameF (shiftF f)
def lowerData (f : PR 2) (x A a : PTm n) : PTm n := GaussianNamedGammaBackwardShift.data f x A a
def upperData (x A : PTm n) : PTm n := GaussianNamedGamma.data (shiftData x) A

def crossing (f : PR 2) (x A a : PTm n) : Fm PTm n :=
  crossEquivalent (lowerF f) (upperF f) (lowerData f x A a) (upperData x A)

theorem gamma_plus_regular (f : PR 2) (x A : PTm n) (hs : Γ ⊢[PRAAx] GaussianNamedRightHalfPlane.source f x A) :
    Γ ⊢[PRAAx] pointCN (upperF f) (upperData x A) :=
  GaussianNamedGamma.name_regular _ _ _ (GaussianEulerNamedShiftInput.original_source f x A hs)

theorem weighted_upper (f : PR 2) (x A : PTm n) (hs : Γ ⊢[PRAAx] GaussianNamedRightHalfPlane.source f x A) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF (minusOneF f) (upperF f)) (multiplyF (productF f) (GaussianNamedGamma.nameF f))
      (multiplyData (minusOneF f) (upperF f) (minusOneData x) (upperData x A))
      (multiplyData (productF f) (GaussianNamedGamma.nameF f) (productData f x) (GaussianNamedGamma.data x A)) := by
  have hf := hs.andE₁
  have compare := GaussianEulerNamedIBPRecurrence.original_named_Gamma_IBP_recurrence f x A hs
  dsimp only [GaussianEulerNamedIBPRecurrence.productData] at compare
  dsimp only [productF, productData, GaussianNamedGoldenRatioProduct.minusF,
    GaussianNamedGoldenRatioProduct.minusData, GaussianNamedGoldenRatioProduct.minusOne,
    minusOneData, GaussianNamedGammaBackwardShift.negativeOne, upperData]
  ipra_name_ring with [hf, GaussianNamedGamma.name_regular f x A hs,
    gamma_plus_regular f x A hs, compare]

theorem crossing_implies_product (f : PR 2) (x A a : PTm n)
    (hs : Γ ⊢[PRAAx] source f x A a) (he : Γ ⊢[PRAAx] crossing f x A a) :
    Γ ⊢[PRAAx] equation f x := by
  let G := GaussianNamedGamma.nameF f
  let g := GaussianNamedGamma.data x A
  have hf := hs.andE₁.andE₁.andE₁
  have hw := GaussianNamedGammaBackwardShift.minus_one_regular f x hf
  have hg := GaussianNamedGamma.name_regular f x A hs.andE₁.andE₁
  have hP : Γ ⊢[PRAAx] pointCN (productF f) (productData f x) := multiply_fast f _ x _ hf hw
  have hAp := positive_gamma_apart f x A (.andI hs.andE₁.andE₁ hs.andE₂)
  dsimp only [crossing, lowerData] at he
  dsimp only [equation]
  ipra_name_ring with [hw, hg, gamma_plus_regular f x A hs.andE₁.andE₁,
    GaussianNamedGammaBackwardShift.name_regular f x A a hs.andE₁, hP,
    GaussianNameReciprocal.name_fast G inverseClock g hg hAp,
    GaussianNameReciprocal.product_one G inverseClock g hg hAp,
    he, GaussianNamedGammaBackwardShift.shifted_product f x A a hs.andE₁,
    weighted_upper f x A hs.andE₁.andE₁]

theorem product_implies_crossing (f : PR 2) (x A a : PTm n)
    (hs : Γ ⊢[PRAAx] source f x A a) (he : Γ ⊢[PRAAx] equation f x) :
    Γ ⊢[PRAAx] crossing f x A a := by
  let W := minusOneF f
  let w := minusOneData x
  have hf := hs.andE₁.andE₁.andE₁
  have hw := GaussianNamedGammaBackwardShift.minus_one_regular f x hf
  have hP : Γ ⊢[PRAAx] pointCN (productF f) (productData f x) := multiply_fast f W x w hf hw
  dsimp only [equation] at he
  dsimp only [crossing, lowerData]
  ipra_name_ring with [hw, GaussianNamedGamma.name_regular f x A hs.andE₁.andE₁,
    gamma_plus_regular f x A hs.andE₁.andE₁,
    GaussianNamedGammaBackwardShift.name_regular f x A a hs.andE₁, hP,
    GaussianNameReciprocal.name_fast W a w hw hs.andE₁.andE₂,
    GaussianNameReciprocal.product_one W a w hw hs.andE₁.andE₂,
    he, GaussianNamedGammaBackwardShift.shifted_product f x A a hs.andE₁,
    weighted_upper f x A hs.andE₁.andE₁]

theorem actual_original_named_Gamma_second_crossing_product_closed (f : PR 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (source f (var 0) (var 1) (var 2) ⟶ Fm.iff (crossing f (var 0) (var 1) (var 2)) (equation f (var 0))) :=
  closeUniv 3 (.impI (.andI (.impI (crossing_implies_product f _ _ _ Prf.hyp1 Prf.hyp0))
    (.impI (product_implies_crossing f _ _ _ Prf.hyp1 Prf.hyp0))))

end LeanProofs.IPRA.Analysis.GaussianNamedGammaSecondCrossingProduct
