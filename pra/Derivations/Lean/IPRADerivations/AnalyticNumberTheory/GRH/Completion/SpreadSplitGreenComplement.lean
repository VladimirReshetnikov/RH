import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitGreenSum

/-! Read off the dimension left by the selected tuples at
the identity. The first entry is a single rational Gaussian
code. Individual character projections need no such encoding. -/

set_option autoImplicit false
set_option maxHeartbeats 670000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalHorner (qmul qadd)
open GaussianRationalNaturalScale (naturalPoint natural_point_add natural_point_mul
  natural_point_represents natScale_as_product)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianRationalFiniteSum (sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def complement (T : PTm 2) (j x G P : PTm n) :=
  qadd (cell P zero zero)
    (qmul (GaussianRationalRiemannRefinement.weight one one G)
      (sum (SpreadClassMass.lift (T*T)) j x)) ≐ naturalPoint one

private theorem reflect {a b : PTm n} (h : Γ ⊢[PRAAx] naturalPoint a ≐ naturalPoint b) :
    Γ ⊢[PRAAx] a ≐ b := by
  have e := GaussianRootAlgebra.equal_re (GaussianFieldTactics.represents_same_of_eq
    (natural_point_represents a) (natural_point_represents b) h)
  apply deriveNat
  simpa only [GaussianRootAlgebra.re_scale,GaussianRootAlgebra.re_one,mul_one] using e

private theorem cancel (G t : PTm n) (hg : Γ ⊢[PRAAx] le one G) :
    Γ ⊢[PRAAx] qmul (naturalPoint G)
      (qmul (GaussianRationalRiemannRefinement.weight one one G) (naturalPoint t)) ≐
        naturalPoint t := by
  have c := TwistThetaFejerWeightedErrors.scaled_constant (naturalPoint t) G hg
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl _))
  refine Prf.eqTrans ?_ ((qmul_congr (.eqRefl _) (natScale_as_product G (naturalPoint t)).eqSymm).eqTrans c)
  ipra_gauss_eq

theorem dimension_sum (T : PTm 2) (p N s A m j x : PTm n)
    (h : Γ ⊢[PRAAx] SpreadSingular.field p N)
    (e : Γ ⊢[PRAAx] complement T j x (survivors p N s) (RegularFrame.ideal p N s A m)) :
    Γ ⊢[PRAAx] RegularFrame.size p N s A m + total T j x ≐ survivors p N s := by
  let G := survivors p N s
  have hg := SpreadSingular.nonempty p N s h
  unfold complement at e
  have unit : Γ ⊢[PRAAx] naturalPoint (G*one) ≐ naturalPoint G := by
    ipra_congr (naturalPoint (var 0) : PTm 1) with [Common.mul_one_right G]
  have f := (qmul_congr (.eqRefl (naturalPoint G)) e).eqTrans ((natural_point_mul G one).eqTrans unit)
  refine reflect ((natural_point_add _ _).eqSymm.eqTrans (Prf.eqTrans ?_ f))
  have c := (qmul_congr (.eqRefl (naturalPoint G))
    (qmul_congr (.eqRefl (GaussianRationalRiemannRefinement.weight one one G))
      (SpreadClassMass.count (T*T) j x))).eqTrans (cancel G (total T j x) hg)
  refine (qadd_congr (RegularFrame.identity_mass p N s A m h).eqSymm c.eqSymm).eqTrans ?_
  ipra_gauss_eq

#print axioms dimension_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Green
