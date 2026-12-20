import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.RootProducts.GaussianRationalRootLogDerivative
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerOrder
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalLowerWithError

/-! # Bounds for the logarithmic derivative of a finite product

For a list of roots counted with multiplicity, a common distance of at least
`1/F` bounds the sum of the simple poles by `length R * F`. Moving between
two points with that clearance costs at most `length R * F^2` times the
displacement. A move of size at most `1/(2F)` retains half the clearance. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace LeanProofs.IPRA.Analysis.GaussianRootSumBounds

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (qmul)
open GaussianRationalLowerBounds (lower inverse_bound reciprocal_identity_of_lower)
open GaussianRationalMetric (bounded qsub distanceBounded)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product_one_left)
open GaussianRationalRootLogDerivative (rootSum term_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- `|z − R_i| ≥ e/F` for every entry of the list `R`. -/
def factorsApart (R z e F : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    lower (qsub (Syn.shift z) (entry (Syn.shift R) (var 0))) (Syn.shift e) (Syn.shift F))

ipra_subst factorsApart [Syn.subst_shift, Syn.shift_subst]

/-- One entry of a list of separated factors. -/
theorem factor_at (R z e F i : PTm n) (h : Γ ⊢[PRAAx] factorsApart R z e F)
    (hi : Γ ⊢[PRAAx] lt i (length R)) : Γ ⊢[PRAAx] lower (qsub z (entry R i)) e F := by
  ipra_elim h at i with [hi] using [factorsApart]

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

/-- A displacement of at most half the clearance preserves the other half. -/
theorem shifted (R c z F : PTm n) (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] factorsApart R c one F)
    (near : Γ ⊢[PRAAx] distanceBounded c z one (two*F)) :
    Γ ⊢[PRAAx] factorsApart R z one (two*F) := by
  ipra_enter [hi] with [hF,far,near] using [subst_factorsApart]
  have h := Common.one_le_mul _ _ Common.one_le_two hF
  exact GaussianRationalLowerWithError.lower_after_error _ _ one one _ (le_refl _) h
    (GaussianRationalLowerOrder.lower_mono _ one _ _ _ hF h (le_of_eq_add (d := zero) (by ipra_ring))
      (factor_at _ _ _ _ _ far hi))
    (translate _ _ _ _ _ near)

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

#print axioms shifted
#print axioms magnitude
#print axioms change

end LeanProofs.IPRA.Analysis.GaussianRootSumBounds
