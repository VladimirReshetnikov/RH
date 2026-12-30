import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianEnergyScaling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselPart

/-! Use a single scaled combination of matrix coefficients. Its
oriented residual and the reverse conjugate sum to twice the
residual for the Hermitian model. -/

set_option autoImplicit false
set_option maxHeartbeats 230000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open SpreadSingular (survivors subst_survivors)
open SpreadDualVolume (dimension matrices subst_dimension subst_matrices)
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (qmul qadd subst_qmul subst_qadd)
open GaussianRationalConjugation (point point_congr point_mul point_sub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_add)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open SpreadGramError (quotient subst_quotient real_fraction real_natural sub_congr)
open SpreadClassPairing (reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reverse_quotient (t s x y u : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (hx : Γ ⊢[PRAAx] point x ≐ u) :
    Γ ⊢[PRAAx] point (quotient t x (qmul (naturalPoint s) y)) ≐
      quotient t u (qmul (naturalPoint s) (point y)) :=
  (point_mul _ _).eqTrans (qmul_congr (real_fraction t ht)
    ((point_sub _ _).eqTrans (sub_congr hx ((point_mul _ _).eqTrans
      (qmul_congr (real_natural s) (.eqRefl _))))))

theorem oriented_mean (t c x y z : PTm n) :
    let a := quotient t x (qmul (naturalPoint (c+c)) y)
    let b := quotient t x (qmul (naturalPoint (c+c)) (point z))
    let u := quotient t x (reflect c y z)
    Γ ⊢[PRAAx] qadd a b ≐ qadd u u := by
  intro a b u
  have e := (natural_point_add (Γ := Γ) c c).eqSymm
  have scale (v : PTm n) := qmul_congr (.eqRefl (SpreadGramError.unitFraction t))
    (sub_congr (.eqRefl x) (qmul_congr e (.eqRefl v)))
  refine (qadd_congr (scale y) (scale (point z))).eqTrans ?_
  unfold u quotient reflect
  ipra_gauss_eq

#print axioms reverse_quotient
#print axioms oriented_mean

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
