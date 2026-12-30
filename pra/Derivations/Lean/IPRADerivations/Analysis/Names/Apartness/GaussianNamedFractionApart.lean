import IPRADerivations.Analysis.Names.Arithmetic.GaussianConstantName
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusLowerBounds

/-! # Apartness of a positive Gaussian fraction

A positive numerator makes the denominator alone sufficient for a
dyadic lower bound. Squaring the fraction and cancelling a copy of its
numerator also gives the rational factor in a scaled square. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedFractionApart

open_ipra

open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianConstantName (constantF constant_at)
open GaussianDominantPairAlgebra (radius_congr radius_multiply)
open GaussianNaturalFraction (fraction fraction_is_radius_point radius_rescale)
open GaussianRationalHorner (qmul positive_product)
open GaussianRationalLowerBounds (radius_lower_of_cross)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRootSchedule (binaryLength binary_length_correct subst_binaryLength)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def height (D : PTm n) := binaryLength D
ipra_subst height [subst_binaryLength]

theorem apart_at (N D h : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (paid : Γ ⊢[PRAAx] le D (unit h*N)) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart constantF h (fraction N D) := by
  have read := (constant_at (Γ := Γ) (GaussianNameReciprocal.anchor h) (fraction N D)).eqTrans
    (fraction_is_radius_point N D hD)
  exact GaussianNameReciprocal.lower_congr read.eqSymm (.eqRefl _)
    (radius_lower_of_cross hD (unit_positive h)
      (le_congr (one_mul D).eqSymm (.eqRefl _) paid))

theorem apart (N D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] GaussianNameReciprocal.apart constantF (height D) (fraction N D) :=
  apart_at N D (height D) hD (le_congr (Common.mul_one_right D) (.eqRefl _)
    (Common.mul_le_mul (binary_length_correct D).andE₁ hN))

theorem square_cancel (N D : PTm n) (hN : Γ ⊢[PRAAx] le one N) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (qmul (fraction N D) (fraction N D)) (fraction one N) ≐
      fraction N (D*D) := by
  have d2 := positive_product D D hD hD
  have point := fraction_is_radius_point N D hD
  have square := (qmul_congr point point).eqTrans (radius_multiply N D N D hD hD)
  refine (qmul_congr square (fraction_is_radius_point one N hN)).eqTrans ?_
  refine (radius_multiply (N*N) (D*D) one N d2 hN).eqTrans ?_
  exact (radius_congr (Common.mul_one_right (N*N)) (.eqRefl _)).eqTrans
    ((radius_rescale N (D*D) N d2 hN).eqTrans (fraction_is_radius_point N (D*D) d2).eqSymm)

theorem square_half (D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] qmul (qmul (fraction two D) (fraction two D)) (fraction one two) ≐
      fraction two (D*D) :=
  square_cancel two D Common.one_le_two hD

#print axioms apart_at
#print axioms apart
#print axioms square_cancel
#print axioms square_half

end LeanProofs.IPRA.Analysis.GaussianNamedFractionApart
