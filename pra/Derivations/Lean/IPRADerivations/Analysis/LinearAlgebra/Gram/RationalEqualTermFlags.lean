import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLabels

/-! # Vanishing terms at link corank zero

The image widths agree for compatible tests. A zero term on either
side bounds both widths by one field block, whereas a positive term
on equal maps requires two blocks. The full-width implications here
are the conclusions of `CutData.field_side`. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open RationalIndependentColumns (selectedRank equal_of_zero_rank)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V J O K b j t τ σ T M N f r c c' : PTm n}

private theorem short_flag {q : PTm n} (hf : Γ ⊢[PRAAx] le one f)
    (short : Γ ⊢[PRAAx] le q (two*f))
    (full : Γ ⊢[PRAAx] le one c ⟶ two*(two*f) ≐ q) :
    Γ ⊢[PRAAx] c ≐ zero := by
  ipra_rcases eq_or_ne c zero as z | ne with [hf,short,full]
  · exact z
  have width := full.impE (OrderTactics.one_le_of_ne_zero ne)
  exact lt_irrefl (two*f) _ (by ipra_le! with [hf,short,width])

theorem flags_of_width (x y : Side n)
    (hf : Γ ⊢[PRAAx] le one f)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (left : Γ ⊢[PRAAx] x.valid P H U V J O b j t (two*(two*f)) τ T M N f)
    (right : Γ ⊢[PRAAx] y.valid P H U V J O b j t (two*(two*f)) σ T M N f)
    (eq : Γ ⊢[PRAAx] x.compatible y H U V K b (two*(two*f)))
    (rank : Γ ⊢[PRAAx] selectedRank P (matSub U V b b) b b ≐ two*(r*f))
    (off : Γ ⊢[PRAAx] matEq U V b b ⟶ (x.cut.term ≐ zero ⋎ y.cut.term ≐ zero))
    (fx : Γ ⊢[PRAAx] le one c ⟶ matEq U V b b ⟶ two*(two*f) ≐ x.cut.q)
    (fy : Γ ⊢[PRAAx] le one c' ⟶ matEq U V b b ⟶ two*(two*f) ≐ y.cut.q) :
    Γ ⊢[PRAAx] r ≐ zero ⟶ (c ≐ zero ⋏ c' ≐ zero) := by
  have widths := x.same_extra y sp pp left right eq
  ipra_enter [z] with [hf,sp,pp,sh,ph,left,right,widths,rank,off,fx,fy]
  have empty := (congrMul (.eqRefl two) ((congrMul z (.eqRefl f)).eqTrans (zero_mul f))).eqTrans
    (mul_zero two)
  have same := equal_of_zero_rank sp pp (rank.eqTrans empty)
  have short := (off.impE same).orE (x.short_of_term sh.wk ph.wk left.wk Prf.hyp0)
    (le_congr widths.wk.eqSymm (.eqRefl _) (y.short_of_term sh.wk ph.wk right.wk Prf.hyp0))
  exact .andI (short_flag hf short (.impI ((fx.wk.impE .hyp0).impE same.wk)))
    (short_flag hf (le_congr widths (.eqRefl _) short) (.impI ((fy.wk.impE .hyp0).impE same.wk)))

#print axioms flags_of_width

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
