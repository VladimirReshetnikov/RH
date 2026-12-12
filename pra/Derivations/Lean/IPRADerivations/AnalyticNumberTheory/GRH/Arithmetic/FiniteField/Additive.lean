import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Product

/-! Addition and subtraction on the same low words as
the reduced product. The working width is large enough
that neither operation needs a further reduction. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

def plus (p d a b : PTm n) := padd p (width d) a b
def minus (p d a b : PTm n) := plus p d a (pneg p (width d) b)

theorem subst_plus {r : ℕ} (σ : Fin n → PTm r) (p d a b : PTm n) :
    Syn.subst σ (plus p d a b) = plus (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [plus,padd,subst_four,subst_width]

theorem subst_minus {r : ℕ} (σ : Fin n → PTm r) (p d a b : PTm n) :
    Syn.subst σ (minus p d a b) = minus (Syn.subst σ p) (Syn.subst σ d) (Syn.subst σ a) (Syn.subst σ b) := by
  simp only [minus,subst_plus,pneg,psmul,subst_four,subst_width,LeanProofs.IPRA.PTm.subst_monus,
    ConciseIPRA.PTm.subst_succ,ConciseIPRA.PTm.subst_zero]

variable {p d H a b : PTm n}

theorem widen (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] lt a (pw p (width d)) :=
  lt_of_lt_of_le ha (pw_le_pw_exp (pos h) (fits d))

theorem plus_lt (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) : Γ ⊢[PRAAx] lt (plus p d a b) (pw p d) :=
  padd_low (pos h) ha hb (fits d)

theorem minus_lt (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) : Γ ⊢[PRAAx] lt (minus p d a b) (pw p d) :=
  plus_lt h ha (pneg_low (pos h) hb (fits d))

theorem minus_self (h : Γ ⊢[PRAAx] valid p d H) (a : PTm n) :
    Γ ⊢[PRAAx] minus p d a a ≐ zero := padd_neg _ _ (pos h) a

theorem minus_mem (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] lt a (pw p d))
    (hb : Γ ⊢[PRAAx] lt b (pw p d)) (e : Γ ⊢[PRAAx] neg (a ≐ b)) :
    Γ ⊢[PRAAx] member p d (minus p d a b) :=
  .andI (minus_lt h ha hb) (.impI (e.wk.impE (eq_of_sub_zero (pos h).wk
    (widen h ha).wk (widen h hb).wk .hyp0)))

theorem distribute (h : Γ ⊢[PRAAx] valid p d H) (a b c : PTm n) :
    Γ ⊢[PRAAx] mul p d H a (plus p d b c) ≐ plus p d (mul p d H a b) (mul p d H a c) :=
  (rmod_congr_arg (pmul_add_right _ _ _ _ _ (pos h))).eqTrans
    (red_add (base h) h.andE₂.andE₂.andE₁ (fits d) (pmul_lt _ _ _ _ (pos h)) (pmul_lt _ _ _ _ (pos h)))

#print axioms minus_mem
#print axioms distribute

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
