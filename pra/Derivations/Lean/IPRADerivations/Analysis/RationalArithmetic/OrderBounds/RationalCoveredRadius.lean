import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalPositiveCover

/-! The positive cover is an absolute radius, including at zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPositiveCover

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open RationalSupMetric (numeratorOf)
open RationalGaussianEmbedding (embed bounded_embed_iff)

theorem radius {n : ℕ} {Γ : List (Fm PTm n)} (q : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalMetric.bounded (embed q) (top q) (bottom q) := by
  apply (bounded_embed_iff q (top q) (positive (Γ := Γ) q).andE₂).iffMpr
  ipra_cases lt_or_le zero (zabs (numeratorOf q)) as [pos,absent]
  · have e := positive_parts pos
    ipra_rw [e.andE₁,e.andE₂]
    exact le_refl _
  · have e := le_antisymm absent (zero_le _)
    ipra_rw [e,zero_mul _]
    exact zero_le _

#print axioms radius

end LeanProofs.IPRA.Analysis.RationalPositiveCover
