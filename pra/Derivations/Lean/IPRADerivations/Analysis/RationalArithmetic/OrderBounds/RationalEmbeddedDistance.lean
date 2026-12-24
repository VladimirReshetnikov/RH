import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalAbsoluteTriangle
import IPRADerivations.Analysis.Polynomials.Division.GaussianRationalSyntheticDivision

/-! # Exact distance tests on the rational axis

An upper bound on the distance of two embedded rationals is equivalent
to the same rational upper bound on the absolute difference. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open GaussianEuclideanDistanceName (fraction)
open GaussianRationalL1 (scalarAbs scalar_abs_represents)
open GaussianRationalMetric (bounded distanceBounded qsub comparison_to_cleared comparison_of_cleared)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSyntheticDivision (qadd_congr)
open RationalArgmin (rationalLE denominator_positive)
open RationalDivision (subtract)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalRepresentations (represents_self)

variable {n : ℕ} {Γ : List (Fm PTm n)} {B : PTm n}

theorem embed_subtract (x y : PTm n) :
    Γ ⊢[PRAAx] embed (subtract x y) ≐ qsub (embed x) (embed y) :=
  (embed_add _ _).eqTrans (qadd_congr (.eqRefl _) (embed_negative _))

theorem bounded_abs_iff (x A : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] Fm.iff (bounded (embed x) A B) (rationalLE (scalarAbs x) (fraction A B)) := by
  have h := bounded_embed_iff (Γ := Γ) x A hB
  have p := scalar_abs_represents (Γ := Γ) x _ _ (represents_self x)
  have q := normalize_preserves_value (ZT.ofNat A) B hB
  refine .andI (.impI ?_) (.impI ?_)
  · exact comparison_of_cleared _ _ _ _ _ _ (denominator_positive x) hB.wk p.wk q.wk
      (le_congr (mul_comm _ _) (.eqRefl _) (h.wk.iffMp Prf.hyp0))
  · exact h.wk.iffMpr (le_congr (mul_comm _ _) (.eqRefl _)
      (comparison_to_cleared _ _ _ _ _ _ p.wk q.wk Prf.hyp0))

theorem distance_abs_iff (x y A : PTm n) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] Fm.iff (distanceBounded (embed x) (embed y) A B)
      (rationalLE (scalarAbs (subtract x y)) (fraction A B)) := by
  have h := bounded_abs_iff (subtract x y) A hB
  exact .andI (.impI (h.wk.iffMp (bound_congr (embed_subtract x y).eqSymm
    (.eqRefl _) (.eqRefl _) Prf.hyp0))) (.impI (bound_congr (embed_subtract x y)
      (.eqRefl _) (.eqRefl _) (h.wk.iffMpr Prf.hyp0)))

#print axioms embed_subtract
#print axioms bounded_abs_iff
#print axioms distance_abs_iff

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
