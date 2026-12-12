import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassCancellation

/-! Sum integer majorants of correlations at a fixed common scale.
A permutation cancellation allows a zero majorant for that row. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul subst_qmul canonical)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianPositiveRealArithmetic (positive positive_congr positive_sum positive_natural)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_right)
open GaussianRationalNaturalScale (naturalPoint natural_point_zero natural_point_add
  subst_naturalPoint natScale_as_product)
open GaussianRationalFiniteSum (sum subst_sum sum_canonical)
open GaussianRationalRiemannRefinement (weight)
open SpreadGramError (natural_order sub_congr)
open TwistThetaFejerWeightedErrors (scaled_constant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def lift (c : PTm 2) : PTm 2 := naturalPoint c

theorem lift_at (c : PTm 2) (i z : PTm n) :
    inst2 (lift c) i z = naturalPoint (inst2 c i z) := by
  simp only [lift,inst2,subst_naturalPoint]

private theorem point_eq {x y : PTm n} (e : Γ ⊢[PRAAx] x ≐ y) :
    Γ ⊢[PRAAx] naturalPoint x ≐ naturalPoint y := by
  ipra_congr (naturalPoint (var 0) : PTm 1) with [e]

theorem count (c : PTm 2) (N z : PTm n) :
    Γ ⊢[PRAAx] sum (lift c) N z ≐ naturalPoint (ap2 (sumF c) N z) := by
  ipra_induct N using [subst_sum,subst_naturalPoint]
  · refine (GaussianRationalFiniteSum.sum_zero _ _).eqTrans (natural_point_zero.eqSymm.eqTrans ?_)
    ipra_congr (naturalPoint (var 0) : PTm 1) with [(sum_zero c z).eqSymm]
  · ipra_step [ih] using [subst_sum,subst_naturalPoint]
    refine (GaussianRationalFiniteSum.sum_succ _ _ _).eqTrans
      ((qadd_congr ih (show _ ⊢[PRAAx] _ ≐ naturalPoint (inst2 c (var 0) (Syn.shift z)) from ?_)).eqTrans ((natural_point_add _ _).eqTrans ?_))
    · rw [lift_at]
      exact .eqRefl _
    · exact point_eq (sum_succ' c _ _).eqSymm

def price (A D v : PTm n) := positive (qsub (naturalPoint A) (qmul (naturalPoint D) v))

ipra_subst price [GaussianPositiveRealArithmetic.subst_positive]

theorem free (X p q : PTm 2) (N J x A D : PTm n)
    (h : Γ ⊢[PRAAx] canceling X p q N J x) :
    Γ ⊢[PRAAx] price A D (sum X N x) := by
  have e := (qmul_congr (.eqRefl (naturalPoint D)) (cancel_row _ _ _ _ _ _ h)).eqTrans (qmul_zero_right _)
  refine positive_congr (Prf.eqTrans ?_ (sub_congr (.eqRefl _) e.eqSymm)) (positive_natural A)
  unfold naturalPoint
  ipra_gauss_eq

private theorem transitive (x y v : PTm n)
    (h : Γ ⊢[PRAAx] positive (qsub x y)) (k : Γ ⊢[PRAAx] positive (qsub y v)) :
    Γ ⊢[PRAAx] positive (qsub x v) := by
  refine positive_congr ?_ (GaussianPositiveRealArithmetic.positive_add _ _ h k)
  ipra_gauss_eq

theorem pay (A D v w : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hv : Γ ⊢[PRAAx] canonical v)
    (h : Γ ⊢[PRAAx] price w D v) (hw : Γ ⊢[PRAAx] le w (D*A)) :
    Γ ⊢[PRAAx] positive (qsub (naturalPoint A) v) := by
  have e := normalize D A _ hd (transitive _ _ _ (natural_order _ _ hw) h)
  have f := (qmul_congr (.eqRefl (weight one one D)) (natScale_as_product D v).eqSymm).eqTrans
    (scaled_constant _ _ hd hv)
  exact positive_congr (sub_congr (.eqRefl _) f) e

#print axioms count
#print axioms pay

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadClassMass
