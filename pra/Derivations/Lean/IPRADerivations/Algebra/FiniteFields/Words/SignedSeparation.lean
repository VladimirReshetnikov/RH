import IPRADerivations.Algebra.FiniteFields.Words.SignedEvaluation

/-! # Separating a linear polynomial at two field elements

Subtract the common term by additive cancellation. A nonzero
linear coefficient would then force the two arguments to agree. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open OrbitRead (scan scan_lt)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H a c b t x A C L : PTm n}

theorem linear_zero_parts (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hc : Γ ⊢[PRAAx] lt c (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) (ht : Γ ⊢[PRAAx] lt t (pw p d))
    (ne : Γ ⊢[PRAAx] neg (b ≐ t))
    (first : Γ ⊢[PRAAx] plus p d a (mul p d H b c) ≐ zero)
    (second : Γ ⊢[PRAAx] plus p d a (mul p d H t c) ≐ zero) :
    Γ ⊢[PRAAx] a ≐ zero ⋏ c ≐ zero := by
  have eq := cancel_plus h (bound h b c) (bound h t c)
    ((swap h _ a).eqTrans (first.eqTrans (second.eqSymm.eqTrans (swap h a _))))
  have van : Γ ⊢[PRAAx] c ≐ zero := by
    ipra_cases (eq_or_ne c zero) as [yes,nz] with [h,hc,hb,ht,ne,eq]
    · exact yes
    exact .botE _ (ne.impE (cancel h (.andI hc nz) hb ht
      ((comm h c b).eqTrans (eq.eqTrans (comm h t c)))))
  ipra_rw [van,right_zero h,plus_zero h ha] at first using [subst_mul,subst_plus]
  exact .andI first van

theorem signed_zero_parts (h : Γ ⊢[PRAAx] valid p d H)
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) (ht : Γ ⊢[PRAAx] lt t (pw p d))
    (ne : Γ ⊢[PRAAx] neg (b ≐ t))
    (first : Γ ⊢[PRAAx] signedValue p d H x b A C L ≐ zero)
    (second : Γ ⊢[PRAAx] signedValue p d H x t A C L ≐ zero) :
    Γ ⊢[PRAAx] scan p d H x A L L ≐ zero ⋏ scan p d H x C L L ≐ zero :=
  linear_zero_parts h (scan_lt h x A L L) (scan_lt h x C L L) hb ht ne first second

#print axioms linear_zero_parts
#print axioms signed_zero_parts

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
