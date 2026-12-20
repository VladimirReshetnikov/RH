import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveCancellation
import IPRADerivations.Analysis.Polynomials.Interpolation.GaussianRationalLagrangeCardinals

/-! Conjugation fixes the rational real axis, including natural points,
unit fractions and the entries of the identity matrix. Multiplication
by a positive integer preserves and reflects nonnegativity. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRealPoints

open_ipra
open ComplexLogarithmRemainder (oneCode)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianNaturalFraction (natural_radius radius_embedding)
open GaussianPositiveRealArithmetic (positive positive_from_representation)
open GaussianRationalConjugation (point point_congr point_embed point_one point_zero)
open GaussianRationalFiberVandermonde (delta)
open GaussianRationalHorner (ofGaussian ofGaussian_canonical ofGaussian_represents qmul)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal delta_symm)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalSyntheticDivision (qone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem point_radius (a b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] point (radiusPoint a b) ≐ radiusPoint a b := by
  have e := radius_embedding a b hb
  exact (point_congr e.eqSymm).eqTrans ((point_embed _).eqTrans e)

theorem point_naturalPoint (a : PTm n) :
    Γ ⊢[PRAAx] point (naturalPoint a) ≐ naturalPoint a :=
  (point_congr (natural_radius a)).eqTrans ((point_radius a one (le_refl one)).eqTrans (natural_radius a).eqSymm)

theorem point_ofGaussian_oneCode {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] point (ofGaussian oneCode d) ≐ ofGaussian oneCode d :=
  point_radius one d hd

theorem qmul_naturalPoint_ofGaussian_oneCode {d : PTm n} (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] qmul (naturalPoint d) (ofGaussian oneCode d) ≐ qone :=
  (GaussianNaturalFraction.clear_natural one d hd).eqTrans (natural_radius one)

theorem point_delta (a b : PTm n) :
    Γ ⊢[PRAAx] point (delta a b) ≐ delta a b := by
  refine .orE (eq_or_ne a b) ?_ ?_
  · ipra_branch same
    have e := delta_equal a b same
    exact (point_congr e).eqTrans (point_one.eqTrans e.eqSymm)
  · ipra_branch diff
    have e := delta_unequal a b diff
    exact (point_congr e).eqTrans (point_zero.eqTrans e.eqSymm)

theorem delta_star (i j : PTm n) : Γ ⊢[PRAAx] point (delta j i) ≐ delta i j :=
  (point_delta j i).eqTrans (delta_symm j i)

theorem fraction_positive (b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] positive (ofGaussian oneCode b) :=
  positive_from_representation _ one b (ofGaussian_canonical _ _ hb) hb
    (ofGaussian_represents _ _ hb)

theorem cancel_natural (b x y : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] positive (qmul (naturalPoint b) (qsub x y))) :
    Γ ⊢[PRAAx] positive (qsub x y) :=
  GaussianPositiveCancellation.positive_cancel_natural hb (qsub_canonical x y) h

#print axioms point_naturalPoint
#print axioms delta_star
#print axioms cancel_natural

end LeanProofs.IPRA.Analysis.GaussianRealPoints
