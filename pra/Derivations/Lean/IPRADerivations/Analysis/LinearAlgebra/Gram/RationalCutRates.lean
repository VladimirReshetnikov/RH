import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalJointCuts
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPairLabels
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalShortTests

/-! # Mixed labels from compatible test families

The two cuts split the same equalizer and have equal common dimensions.
Their exceptional widths thus agree. An empty tail forces equality of
the maps, so a vanishing term on either side bounds both widths. -/

set_option autoImplicit false
set_option maxHeartbeats 820000
set_option maxRecDepth 10500

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.Side

open_ipra
open RationalIndependentColumns (nullity equal_of_zero_rank)
open RationalMatrixAlgebra (matEq)
open RationalMatrixTraceAndProjectors (matSub)
open RationalSymmetricFactorization (symmetric positivePivots)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {P H U V J O K b j t e τ σ T M N f k i : PTm n}

theorem short_of_term (x : Side n)
    (sh : Γ ⊢[PRAAx] symmetric H b) (ph : Γ ⊢[PRAAx] positivePivots H b)
    (h : Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f)
    (hc : Γ ⊢[PRAAx] x.cut.term ≐ zero) :
    Γ ⊢[PRAAx] le x.cut.q (two*f) := by
  unfold valid at h
  dsimp only at h
  ipra_rcases h as ⟨prep,cert,_,_,hd,_,_,budget⟩
  exact x.cut.short_tests sh ph cert (x.cut.kernel prep).andE₂ budget hd hc

private theorem equal_right {p q r s : PTm n}
    (size : Γ ⊢[PRAAx] p ≐ r) (width : Γ ⊢[PRAAx] p+q ≐ r+s) :
    Γ ⊢[PRAAx] q ≐ s :=
  le_antisymm (by ipra_le! with [size,width]) (by ipra_le! with [size,width])

theorem same_extra (x y : Side n)
    (sp : Γ ⊢[PRAAx] symmetric P b) (pp : Γ ⊢[PRAAx] positivePivots P b)
    (left : Γ ⊢[PRAAx] x.valid P H U V J O b j t e τ T M N f)
    (right : Γ ⊢[PRAAx] y.valid P H U V J O b j t e σ T M N f)
    (eq : Γ ⊢[PRAAx] x.compatible y H U V K b e) :
    Γ ⊢[PRAAx] x.cut.q ≐ y.cut.q := by
  have span := x.cut.projected_span y.cut sp pp left.andE₁ right.andE₁ left.andE₂.andE₁
    right.andE₂.andE₁ eq left.andE₂.andE₂.andE₂.andE₁ right.andE₂.andE₂.andE₂.andE₁
  have width := left.andE₁.andE₂.andE₁.eqSymm.eqTrans right.andE₁.andE₂.andE₁
  exact equal_right span.andE₁ width

theorem mixed_labels (x y : Side n)
    (hf : Γ ⊢[PRAAx] le one f)
    (sp : Γ ⊢[PRAAx] symmetric P (two*f*k)) (pp : Γ ⊢[PRAAx] positivePivots P (two*f*k))
    (sh : Γ ⊢[PRAAx] symmetric H (two*f*k)) (ph : Γ ⊢[PRAAx] positivePivots H (two*f*k))
    (left : Γ ⊢[PRAAx] x.valid P H U V J O (two*f*k) j t e τ T M N f)
    (right : Γ ⊢[PRAAx] y.valid P H U V J O (two*f*k) j t e σ T M N f)
    (eq : Γ ⊢[PRAAx] x.compatible y H U V K (two*f*k) e)
    (rows : Γ ⊢[PRAAx] e ≐ two*(two*f))
    (ker : Γ ⊢[PRAAx] nullity P (matSub U V (two*f*k) (two*f*k)) (two*f*k) (two*f*k) ≐ two*f*i)
    (off : Γ ⊢[PRAAx] matEq U V (two*f*k) (two*f*k) ⟶ (x.cut.term ≐ zero ⋎ y.cut.term ≐ zero)) :
    let r := monus k i
    let s := monus (monus k one) (quo x.cut.p (two*f))
    Γ ⊢[PRAAx] (r ≐ zero ⋏ s ≐ zero) ⋎ (le one r ⋏ le s (r+one)) := by
  have widths := x.same_extra y sp pp left right eq
  refine x.cut.mixed_labels hf sp pp left.andE₁ left.andE₂.andE₁ rows ker (.impI ?_)
  have rank := left.andE₁.andE₂.andE₂.andE₁.wk.eqTrans (u := zero) Prf.hyp0
  have vanish := off.wk.impE (equal_of_zero_rank sp.wk pp.wk rank)
  exact vanish.orE (x.short_of_term sh.wk.wk ph.wk.wk left.wk.wk Prf.hyp0)
    (le_congr widths.wk.wk.eqSymm (.eqRefl _) (y.short_of_term sh.wk.wk ph.wk.wk right.wk.wk Prf.hyp0))

#print axioms same_extra
#print axioms mixed_labels

end LeanProofs.IPRA.Analysis.PairedDiscriminants.Side
