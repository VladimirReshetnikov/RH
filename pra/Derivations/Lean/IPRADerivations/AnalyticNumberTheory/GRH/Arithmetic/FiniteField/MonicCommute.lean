import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicPadding

/-! Two linear factors may be adjoined in either order.
Compare the expanded expressions on each consecutive triple
of coefficients and use uniqueness of the encoding. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic

open_ipra exports
open LeanProofs.IPRA.Foundations.ConstantRadixPacking (packed subst_packed packed_lt packed_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a b k w : PTm n}

theorem interchange (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    {z : PTm n} (hz : Γ ⊢[PRAAx] lt z (pw p d)) :
    Γ ⊢[PRAAx] mul p d H a (mul p d H b z) ≐ mul p d H b (mul p d H a z) := by
  refine (assoc h ha hb hz).eqSymm.eqTrans (Prf.eqTrans ?_ (assoc h hb ha hz))
  ipra_rw [comm h a b] using [subst_mul]

theorem triple (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (x y : PTm n) {z : PTm n} (hz : Γ ⊢[PRAAx] lt z (pw p d)) :
    Γ ⊢[PRAAx] combine p d H a (combine p d H b x y) (combine p d H b y z) ≐
      combine p d H b (combine p d H a x y) (combine p d H a y z) := by
  unfold combine
  ipra_rw [distribute h a,distribute h b,interchange h ha hb hz] using [subst_plus,subst_mul]
  exact exchange h _ _ _ _

theorem twice (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (hw : Γ ⊢[PRAAx] small p d k w) (i : PTm n) :
    Γ ⊢[PRAAx] lower p d (adjoin p d H a (succ k) (adjoin p d H b k w)) i ≐
      lower p d (adjoin p d H b (succ k) (adjoin p d H a k w)) i := by
  refine (adjoin_all h a i (adjoin_small h b k w)).eqTrans
    (Prf.eqTrans ?_ (adjoin_all h b i (adjoin_small h a k w)).eqSymm)
  ipra_rw [adjoin_all h b i hw,adjoin_slot h b i hw,adjoin_all h a i hw,adjoin_slot h a i hw]
    using [subst_combine]
  exact triple h ha hb _ _ (before_lt h _ _)

theorem commute (h : Γ ⊢[PRAAx] valid p d H)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) (hb : Γ ⊢[PRAAx] lt b (pw p d))
    (hw : Γ ⊢[PRAAx] small p d k w) :
    Γ ⊢[PRAAx] adjoin p d H a (succ k) (adjoin p d H b k w) ≐
      adjoin p d H b (succ k) (adjoin p d H a k w) := by
  refine Monic.ext h (adjoin_small h _ _ _) (adjoin_small h _ _ _) ?_
  ipra_enter [hi] with [h,ha,hb,hw] using [subst_adjoin,subst_small,subst_valid]
  exact twice h ha hb hw _

#print axioms interchange
#print axioms triple
#print axioms commute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.Monic
