import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicGramPower
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalNormalizedProduct

/-! # Splitting the cyclic factor off a two-group product bound

Give the first factor the cyclic difference bound alone. The
second factor can use all of the remaining short-column budget
and all of the auxiliary budget. -/

set_option autoImplicit false
set_option maxHeartbeats 762000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra


open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one_left)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDivision (divide divide_multiply_right)
open RationalGaussianEmbedding (embed embed_congr embed_multiply bounded_embed_iff)
open RationalSupMetric (numeratorOf denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem product_price {g y Z k f u w a b d h : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hh : Γ ⊢[PRAAx] le one h)
    (hg : Γ ⊢[PRAAx] bounded (embed g) (pw (pw (two+two) f) u) one)
    (hy : Γ ⊢[PRAAx] bounded (embed (divide y Z)) (pw (k*a) u*pw d w) (pw b u*pw h w)) :
    let c := bound (natCode k) f
    let t := divide (multiply g y) Z
    Γ ⊢[PRAAx] le (zabs (numeratorOf t)*(pw (denominatorOf c*b) u*pw h w))
      (denominatorOf t*(pw (zabs (numeratorOf c)*a) u*pw d w)) := by
  intro c t
  have cap := integer_cap (Γ := Γ) k f
  have eq : Γ ⊢[PRAAx] embed t ≐ qmul (embed g) (embed (divide y Z)) :=
    (embed_congr (divide_multiply_right g y Z)).eqTrans (embed_multiply _ _)
  have den := Common.one_le_mul _ _ (pw_one_le hb u) (pw_one_le hh w)
  have price := bounded_product_one_left den hg hy
  have num : Γ ⊢[PRAAx] pw (pw (two+two) f) u * (pw (k*a) u * pw d w) ≐
      pw (zabs (numeratorOf c)*a) u * pw d w := by
    have factor : Γ ⊢[PRAAx] zabs (numeratorOf c)*a ≐ pw (two+two) f*(k*a) :=
      (congrMul cap.andE₁ (.eqRefl a)).eqTrans (by ipra_ring)
    have split := (congrAp2 powF (.eqRefl u) factor).eqTrans (pw_mul_bases _ _ u)
    exact (mul_assoc _ _ _).eqSymm.eqTrans (congrMul split.eqSymm (.eqRefl _))
  have deq : Γ ⊢[PRAAx] pw (denominatorOf c*b) u * pw h w ≐ pw b u * pw h w :=
    congrMul (congrAp2 powF (.eqRefl u) ((congrMul cap.andE₂ (.eqRefl b)).eqTrans (one_mul b)))
      (.eqRefl _)
  have hden := le_congr (.eqRefl _) deq.eqSymm den
  have bnd := bound_congr eq.eqSymm num deq.eqSymm price
  exact le_congr (.eqRefl _) (mul_comm _ _) ((bounded_embed_iff t _ hden).iffMp bnd)

#print axioms product_price

end LeanProofs.IPRA.Analysis.RationalCyclicAction
