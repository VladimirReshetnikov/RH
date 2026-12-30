import IPRADerivations.Analysis.RationalArithmetic.RationalDivision
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # A rational product after division by a common scale

A bound for the first factor also bounds the normalized product
if the second factor divided by the scale lies in the unit ball. -/

set_option autoImplicit false
set_option maxHeartbeats 320000
set_option maxRecDepth 18500

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra


open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open RationalArithmetic (multiply)
open RationalDivision (divide divide_multiply_right)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g y Z a b : PTm n}

theorem normalized_product_bound (hden : Γ ⊢[PRAAx] le one b)
    (bound : Γ ⊢[PRAAx] bounded (embed g) a b)
    (hsmall : Γ ⊢[PRAAx] bounded (embed (divide y Z)) one one) :
    let u := divide (multiply g y) Z
    Γ ⊢[PRAAx] le (zabs (numeratorOf u)*b) (denominatorOf u*a) := by
  intro u
  have eq : Γ ⊢[PRAAx] embed u ≐ qmul (embed g) (embed (divide y Z)) :=
    (embed_congr (divide_multiply_right g y Z)).eqTrans (embed_multiply g (divide y Z))
  have radius := bound_congr eq.eqSymm (Common.mul_one_right a) (.eqRefl b)
    (bounded_product_one_right hden bound hsmall)
  exact le_congr (.eqRefl _) (mul_comm _ _) ((bounded_embed_iff u a hden).iffMp radius)

#print axioms normalized_product_bound

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
