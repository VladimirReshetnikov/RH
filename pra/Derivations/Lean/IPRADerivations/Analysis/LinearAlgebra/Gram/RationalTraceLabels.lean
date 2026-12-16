import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCutRates
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPreparedAtRank

/-! # Common labels for trace coordinates

The ambient dimension counts field blocks first. Only the arithmetic
on widths needs the opposite order of the factors. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open RationalIndependentColumns (nullity selectedRank equal_of_zero_rank zero_rank_of_equal rank_nullity)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)
open private short_zero from IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairLabels

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V J O K j t τ σ T M N f k i : PTm n}

theorem trace_labels (x y : Side n)
    (hf : Γ ⊢[PRAAx] le one f)
    (sp : Γ ⊢[PRAAx] symmetric P (k*(two*f))) (pp : Γ ⊢[PRAAx] positivePivots P (k*(two*f)))
    (sh : Γ ⊢[PRAAx] symmetric H (k*(two*f))) (ph : Γ ⊢[PRAAx] positivePivots H (k*(two*f)))
    (left : Γ ⊢[PRAAx] x.valid P H U V J O (k*(two*f)) j t (two*(two*f)) τ T M N f)
    (right : Γ ⊢[PRAAx] y.valid P H U V J O (k*(two*f)) j t (two*(two*f)) σ T M N f)
    (eq : Γ ⊢[PRAAx] x.compatible y H U V K (k*(two*f)) (two*(two*f)))
    (ker : Γ ⊢[PRAAx] nullity P (matSub U V (k*(two*f)) (k*(two*f))) (k*(two*f)) (k*(two*f)) ≐ two*f*i)
    (rank : Γ ⊢[PRAAx] selectedRank P (matSub U V (k*(two*f)) (k*(two*f))) (k*(two*f)) (k*(two*f)) ≐
      two*(monus k i*f))
    (off : Γ ⊢[PRAAx] matEq U V (k*(two*f)) (k*(two*f)) ⟶
      (x.cut.term ≐ zero ⋎ y.cut.term ≐ zero)) :
    let r := monus k i
    let s := monus (monus k one) (quo x.cut.p (two*f))
    Γ ⊢[PRAAx] (r ≐ zero ⋏ s ≐ zero) ⋎ (le one r ⋏ le s (r+one)) := by
  intro r s
  have hw := Common.one_le_mul _ _ Common.one_le_two hf
  have widths := x.same_extra y sp pp left right eq
  have prep := x.cut.prepared_at_rank left.andE₁ rank
  have size := (mul_comm (two*f) k).eqTrans prep.andE₁
  have bound := x.cut.label_bound k hf prep left.andE₂.andE₁ (.eqRefl _) ker
  ipra_rcases eq_or_ne r zero as z | ne with [hw,size,bound,widths,sp,pp,sh,ph,left,right,rank,off]
  · have empty := congrMul (.eqRefl two) ((congrMul z (.eqRefl f)).eqTrans (zero_mul f))
    have vz := empty.eqTrans (mul_zero two)
    have vanish := off.impE (equal_of_zero_rank sp pp (rank.eqTrans vz))
    refine .orI₁ (.andI z (short_zero hw size vz ?_))
    exact vanish.orE (x.short_of_term sh.wk ph.wk left.wk Prf.hyp0)
      (le_congr widths.wk.eqSymm (.eqRefl _) (y.short_of_term sh.wk ph.wk right.wk Prf.hyp0))
  exact .orI₂ (.andI (OrderTactics.one_le_of_ne_zero ne)
    (Order.monus_le_of_le_add (le_congr (.eqRefl _) (by ipra_ring) bound)))

theorem trace_same_label (x : Side n)
    (hf : Γ ⊢[PRAAx] le one f)
    (sp : Γ ⊢[PRAAx] symmetric P (k*(two*f))) (pp : Γ ⊢[PRAAx] positivePivots P (k*(two*f)))
    (left : Γ ⊢[PRAAx] x.valid P H U V J O (k*(two*f)) j t (two*(two*f)) τ T M N f)
    (same : Γ ⊢[PRAAx] matEq U V (k*(two*f)) (k*(two*f))) :
    Γ ⊢[PRAAx] le (monus (monus k one) (quo x.cut.p (two*f))) one := by
  let b := k*(two*f)
  have rank := zero_rank_of_equal sp pp same
  have ker := ((rank_nullity (matSub U V b b) b sp pp).eqTrans
    ((congrAdd rank (.eqRefl _)).eqTrans (zero_add _))).eqSymm.eqTrans (mul_comm k (two*f))
  have bound := x.cut.label_bound k hf left.andE₁ left.andE₂.andE₁ (.eqRefl _) ker
  have z : Γ ⊢[PRAAx] le (monus k k) zero := Order.monus_le_of_le_add (by ipra_le!)
  apply Order.monus_le_of_le_add
  ipra_le! with [z,bound]

#print axioms trace_labels
#print axioms trace_same_label

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
