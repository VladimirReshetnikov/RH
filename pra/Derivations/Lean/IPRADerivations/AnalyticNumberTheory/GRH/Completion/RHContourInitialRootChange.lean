import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialDeterminant
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealModelReference

/-! Rounding changes each reciprocal in the logarithmic derivative
by at most the displacement times the product of its two inverse
clearances. This estimate counts roots with multiplicity. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialRootChange

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded qsub distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product_one_left)
open GaussianRationalRootLogDerivative (rootSum term_at)
open TubeMarksNodes (factorsApart subst_factorsApart factor_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem inverse (x y F A B : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hB : Γ ⊢[PRAAx] le one B)
    (hx : Γ ⊢[PRAAx] lower x one F) (hy : Γ ⊢[PRAAx] lower y one F)
    (near : Γ ⊢[PRAAx] distanceBounded x y A B) :
    Γ ⊢[PRAAx] distanceBounded (reciprocal x) (reciprocal y) (F*(F*A)) B := by
  have cx := reciprocal_identity_of_lower x one F (le_refl _) hF hx
  have cy := reciprocal_identity_of_lower y one F (le_refl _) hF hy
  have delta : Γ ⊢[PRAAx] qsub (reciprocal x) (reciprocal y) ≐
      qmul (reciprocal x) (qmul (reciprocal y) (qsub y x)) := by ipra_gauss_eq with [cx,cy]
  exact bound_congr delta.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one_left hB (inverse_bound x one F (le_refl _) hF hx)
      (bounded_product_one_left hB (inverse_bound y one F (le_refl _) hF hy)
        (distance_symmetric x y A B hB near)))

theorem translate (x y a A B : PTm n) (near : Γ ⊢[PRAAx] distanceBounded x y A B) :
    Γ ⊢[PRAAx] distanceBounded (qsub x a) (qsub y a) A B :=
  bound_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) near

theorem magnitude (R x F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] factorsApart R x one F) :
    Γ ⊢[PRAAx] bounded (rootSum R (length R) x) (length R*F) one := by
  unfold rootSum
  ipra_qsum_bound [hi] with [hF,far] using [subst_length,subst_factorsApart]
  exact bound_congr (term_at _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (inverse_bound _ _ _ (le_refl _) hF (factor_at _ _ _ _ _ far hi))

theorem change (R x y F A B : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (hB : Γ ⊢[PRAAx] le one B)
    (hx : Γ ⊢[PRAAx] factorsApart R x one F) (hy : Γ ⊢[PRAAx] factorsApart R y one F)
    (near : Γ ⊢[PRAAx] distanceBounded x y A B) :
    Γ ⊢[PRAAx] distanceBounded (rootSum R (length R) x) (rootSum R (length R) y)
      (length R*(F*(F*A))) B := by
  unfold rootSum
  ipra_qsum_dist (F*(F*A)) B [hi] with [hF,hB,hx,hy,near] using [subst_length,subst_factorsApart]
  exact distance_congr (term_at _ _ _).eqSymm (term_at _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (inverse _ _ _ _ _ hF hB (factor_at _ _ _ _ _ hx hi) (factor_at _ _ _ _ _ hy hi)
      (translate _ _ _ _ _ near))

#print axioms magnitude
#print axioms change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialRootChange
