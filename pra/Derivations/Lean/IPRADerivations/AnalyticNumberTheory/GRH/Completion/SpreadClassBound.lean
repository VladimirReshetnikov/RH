import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassCorrelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadLevelMass

/-! A bound on unnormalized correlations pays the product group
mean-square estimate and hence both level character tests. -/

set_option autoImplicit false
set_option maxHeartbeats 420000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul ofGaussian_canonical)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive positive_embed positive_multiply positive_congr)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natScale_as_product)
open GaussianEuclideanDistanceName (fraction_represents)
open GaussianRationalRiemannRefinement (weight)
open TwistThetaFejerNormalizedMean (unit_weight)
open TwistThetaFejerWeightedErrors (scaled_constant)
open SpreadGramError (sub_congr)
open SpreadLevelProduct (Factor first second product data)
open SpreadClassPairing (meanEnergy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem distribute (u a b : PTm n) :
    Γ ⊢[PRAAx] qmul u (qsub a b) ≐ qsub (qmul u a) (qmul u b) := by ipra_gauss_eq

theorem normalize (G a x : PTm n) (hg : Γ ⊢[PRAAx] le one G)
    (h : Γ ⊢[PRAAx] positive (qsub (naturalPoint (G*a)) x)) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint a) (qmul (weight one one G) x)) := by
  have hw := positive_congr (unit_weight G hg)
    (positive_embed _ (GaussianRationalL1.nonnegative_of_representation _ _ _ hg (fraction_represents one G hg)))
  have price : Γ ⊢[PRAAx] qmul (weight one one G) (naturalPoint (G*a)) ≐ naturalPoint a := by
    refine (qmul_congr (.eqRefl _) ((natural_point_mul G a).eqSymm.eqTrans
      (natScale_as_product G (naturalPoint a)).eqSymm)).eqTrans ?_
    exact scaled_constant _ _ hg (ofGaussian_canonical _ _ (le_refl _))
  exact positive_congr ((distribute _ _ _).eqTrans (sub_congr price (.eqRefl _)))
    (positive_multiply _ _ hw h)

theorem mass_bound (Y p q r s : PTm 2) (N G x y : PTm n)
    (hg : Γ ⊢[PRAAx] le one G) (h : Γ ⊢[PRAAx] action p q r s N G x y)
    (cap : Γ ⊢[PRAAx] positive (qsub (naturalPoint (G*two)) (correlations Y p N G x y))) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (meanEnergy Y p N G x y)) :=
  positive_congr (sub_congr (.eqRefl _) (correlation _ _ _ _ _ _ _ _ _ hg h).eqSymm)
    (normalize _ _ _ hg cap)

theorem levels (l r : Factor n) (Y q a c : PTm 2) (b d v : PTm n) :
    let G := l.size*r.size
    let p := product l.perm r.perm
    let w := data r.size (l.parameters b d) (r.parameters b d)
    (Γ ⊢[PRAAx] l.conditions Y first G b d r.size v) →
    (Γ ⊢[PRAAx] r.conditions Y second G b d r.size v) →
    (Γ ⊢[PRAAx] action p q a c G G w v) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint (G*two)) (correlations Y p G G w v))) →
    (Γ ⊢[PRAAx] (l.level G).tests b d ⋏ (r.level G).tests b d) := by
  intro G p w left right act cap
  have hg : Γ ⊢[PRAAx] le one G := GaussianRationalHorner.positive_product _ _ left.andE₁ right.andE₁
  exact SpreadLevelProduct.both l r Y b d v left right (mass_bound Y p q a c G G w v hg act cap)

#print axioms levels

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
