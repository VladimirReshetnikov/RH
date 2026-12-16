import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCommonLabel
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEqualizerRank

/-! # Comparing common and ambient codimension labels

A short exceptional block when the tail is empty forces the common
label to vanish. Without that extra hypothesis, equality of the two
maps still bounds the common label by one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut

open_ipra
open RationalExceptionalImage (certificate)
open RationalIndependentColumns (nullity rank_from_nullity zero_rank_of_equal rank_nullity)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V G e m τ M f R i k : PTm n}

private theorem short_zero {w p q : PTm n}
    (hw : Γ ⊢[PRAAx] le one w) (size : Γ ⊢[PRAAx] w*k ≐ p+q+m)
    (empty : Γ ⊢[PRAAx] m ≐ zero) (cap : Γ ⊢[PRAAx] le q w) :
    Γ ⊢[PRAAx] monus (monus k one) (quo p w) ≐ zero := by
  have div := Division.lt_mul_succ_quo (x := p) (Common.pos_of_one_le hw)
  have full : Γ ⊢[PRAAx] lt (w*k) (w*succ (quo p w+one)) := by
    ipra_le! with [div,size,empty,cap]
  have strict := AlgebraTactics.mul_cancel_lt full
  refine le_antisymm (Order.monus_le_of_le_add (Order.monus_le_of_le_add ?_)) (zero_le _)
  ipra_le! with [strict]

theorem mixed_labels (x : Cut n)
    (hf : Γ ⊢[PRAAx] le one f)
    (sp : Γ ⊢[PRAAx] symmetric P (two*f*k)) (pp : Γ ⊢[PRAAx] positivePivots P (two*f*k))
    (data : Γ ⊢[PRAAx] x.prepared P H U V G (two*f*k) e m τ M f)
    (h : Γ ⊢[PRAAx] certificate (matMul G x.extra e (two*f*k) x.q) R e x.q)
    (rows : Γ ⊢[PRAAx] e ≐ two*(two*f))
    (ker : Γ ⊢[PRAAx] nullity P (matSub U V (two*f*k) (two*f*k)) (two*f*k) (two*f*k) ≐ two*f*i)
    (short : Γ ⊢[PRAAx] m ≐ zero ⟶ le x.q (two*f)) :
    let r := monus k i
    let s := monus (monus k one) (quo x.p (two*f))
    Γ ⊢[PRAAx] (r ≐ zero ⋏ s ≐ zero) ⋎ (le one r ⋏ le s (r+one)) := by
  intro r s
  have hw := Common.one_le_mul _ _ Common.one_le_two hf
  have rank := data.andE₂.andE₂.andE₁.eqSymm.eqTrans (rank_from_nullity sp pp hw ker)
  have size := data.andE₁
  have bound := x.label_bound k hf data h rows ker
  ipra_rcases eq_or_ne r zero as z | ne with [hw,rank,size,bound,short]
  · have empty := rank.eqTrans ((congrMul (.eqRefl _) z).eqTrans (mul_zero _))
    exact .orI₁ (.andI z (short_zero hw size empty (short.impE empty)))
  exact .orI₂ (.andI (OrderTactics.one_le_of_ne_zero ne)
    (Order.monus_le_of_le_add (le_congr (.eqRefl _) (by ipra_ring) bound)))

theorem same_labels (x : Cut n)
    (hf : Γ ⊢[PRAAx] le one f)
    (sp : Γ ⊢[PRAAx] symmetric P (two*f*k)) (pp : Γ ⊢[PRAAx] positivePivots P (two*f*k))
    (data : Γ ⊢[PRAAx] x.prepared P H U V G (two*f*k) e m τ M f)
    (h : Γ ⊢[PRAAx] certificate (matMul G x.extra e (two*f*k) x.q) R e x.q)
    (rows : Γ ⊢[PRAAx] e ≐ two*(two*f))
    (same : Γ ⊢[PRAAx] matEq U V (two*f*k) (two*f*k)) :
    Γ ⊢[PRAAx] le (monus (monus k one) (quo x.p (two*f))) one := by
  have rank := zero_rank_of_equal sp pp same
  have ker := ((rank_nullity (matSub U V (two*f*k) (two*f*k)) (two*f*k) sp pp).eqTrans
    ((congrAdd rank (.eqRefl _)).eqTrans (zero_add _))).eqSymm
  have z : Γ ⊢[PRAAx] le (monus k k) zero := Order.monus_le_of_le_add (by ipra_le!)
  have bound := x.label_bound k hf data h rows ker
  apply Order.monus_le_of_le_add
  ipra_le! with [z,bound]

#print axioms mixed_labels
#print axioms same_labels

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Cut
