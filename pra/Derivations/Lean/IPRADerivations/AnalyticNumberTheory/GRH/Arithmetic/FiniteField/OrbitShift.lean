import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.OrbitPadding
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Polynomials.RootCount

/-! Reading the product with X shifts the digit stream and
appends one final zero. This accounts for the unreduced product
before the defining relation is applied. -/

set_option autoImplicit false
set_option maxHeartbeats 630000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H x u v w k L : PTm n}

def raise (p d u : PTm n) := pmul p (width d) (xw p one) u
theorem subst_raise {r : ℕ} (σ : Fin n → PTm r) (p d u : PTm n) :
    Syn.subst σ (raise p d u) = raise (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ u) := by
  simp only [raise,subst_pmul,subst_width,subst_xw,one,ConciseIPRA.PTm.subst_succ,
    ConciseIPRA.PTm.subst_zero]

theorem shift_digit (h : Γ ⊢[PRAAx] valid p d H) (u : PTm n) (hk : Γ ⊢[PRAAx] lt k d) :
    Γ ⊢[PRAAx] coef p (raise p d u) (succ k) ≐ coef p u k := by
  have hp := pos h
  have v : Γ ⊢[PRAAx] lt (succ k) (width d) := by ipra_le! with [hk] using [width]
  have e : Γ ⊢[PRAAx] xw p one ≐ one * pw p one := zero_add _
  refine (coef_congr (.eqRefl _) (four_congr mulProg (.eqRefl _) (.eqRefl _) e (.eqRefl _))
    (.eqRefl _)).eqTrans ((pmul_coef _ _ _ _ hp v).eqTrans ?_)
  have a := mono_conv (s := one) (D := u) hp (base h) (Order.succ_le_succ (zero_le k))
  ipra_rw [a,one_mul,succ_monus_succ,monus_zero] using [subst_coef]
  exact (Division.div_mod_of_lt (Common.pos_of_one_le hp) (coef_lt _ _ _ hp)).andE₂

theorem shift_zero (h : Γ ⊢[PRAAx] valid p d H) (u : PTm n) :
    Γ ⊢[PRAAx] coef p (raise p d u) zero ≐ zero := by
  have hp := pos h
  have e : Γ ⊢[PRAAx] xw p one ≐ one * pw p one := zero_add _
  refine (coef_congr (.eqRefl _) (four_congr mulProg (.eqRefl _) (.eqRefl _) e (.eqRefl _))
    (.eqRefl _)).eqTrans ((pmul_coef _ _ _ _ hp (le_trans h.andE₂.andE₁ (fits d))).eqTrans ?_)
  exact (congrAp2 remF (mono_conv_below hp (le_refl one)) (.eqRefl _)).eqTrans (rem_zero_left hp)

theorem shift_scan (h : Γ ⊢[PRAAx] valid p d H) (x u : PTm n) (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] scan p d H x (raise p d u) (succ d) k ≐ scan p d H x u d k := by
  ipra_induct_upto k using [subst_scan,subst_raise]
  · exact (start _ _ _ _ _ _).eqTrans (start _ _ _ _ _ _).eqSymm
  · ipra_step [ih,hi] with [h,hk] using [subst_valid,subst_scan,subst_raise]
    have v := le_trans hi hk
    have c := shift_digit h (Syn.shift u) (Common.monus_succ_lt _ _ v)
    ipra_rw [next_digit,next_digit,ih,succ_monus_succ,Common.monus_succ_of_lt v,c]
      using [subst_scan,subst_plus,subst_mul,subst_coef]

theorem shift (h : Γ ⊢[PRAAx] valid p d H) (x u : PTm n) :
    Γ ⊢[PRAAx] scan p d H x (raise p d u) (succ d) (succ d) ≐ mul p d H (read p d H x u) x := by
  refine (next_digit _ _ _ _ _ _ _).eqTrans ?_
  ipra_rw [monus_self,shift_zero h,shift_scan h x u (le_refl d)] using [subst_plus,subst_mul,subst_coef]
  exact plus_zero h (bound h _ _)

#print axioms shift_digit
#print axioms shift_scan
#print axioms shift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField.OrbitRead
