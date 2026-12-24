import IPRADerivations.Analysis.Geometry.Distances.GaussianEuclideanDistanceName
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Core.LinearCombination

/-! # Transferring a radius bound across a unit fraction

A factor 1/m on an embedded scalar can be moved to the other side
of the bound without assuming that the scalar code is normalized. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_represents)
open GaussianRationalMetric (bounded)
open RationalArgmin (denominator_positive)
open RationalArithmetic (multiply represents)
open RationalRepresentations (represents_self represents_multiply scalar_congr)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m : PTm n}

theorem bounded_unit_fraction_iff (x B : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] Fm.iff (bounded (embed (multiply x (fraction one m))) B one)
      (bounded (embed x) (m*B) one) := by
  have value : Γ ⊢[PRAAx] represents (multiply x (fraction one m))
      (numeratorOf x) (denominatorOf x*m) := by
    refine scalar_congr (.eqRefl _) ?_ (.eqRefl _)
      (represents_multiply _ _ _ _ _ _ (represents_self x) (fraction_represents one m hm))
    ipra_lc
  have hd := Common.one_le_mul _ _ (denominator_positive x) hm
  have left := bounded_fraction_iff B hd (le_refl one) value
  have right := bounded_embed_iff (Γ := Γ) x (m*B) (le_refl one)
  have eq : Γ ⊢[PRAAx] B*(denominatorOf x*m) ≐ (m*B)*denominatorOf x := by ipra_ring
  exact .andI
    (.impI (right.wk.iffMpr (le_congr (.eqRefl _) eq.wk (left.wk.iffMp Prf.hyp0))))
    (.impI (left.wk.iffMpr (le_congr (.eqRefl _) eq.wk.eqSymm (right.wk.iffMp Prf.hyp0))))

#print axioms bounded_unit_fraction_iff

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
