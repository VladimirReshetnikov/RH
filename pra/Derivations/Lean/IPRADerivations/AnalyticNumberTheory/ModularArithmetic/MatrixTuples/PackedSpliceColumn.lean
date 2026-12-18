import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCyclicColumn

/-! # Cancellation of the leading block in the first column of a splice -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open GRH (coef_zero_word rem_zero_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N d t C B a i : PTm n}

def spliceVector (p d t a : PTm n) :=
  vertical p d t one (basisColumn p d zero one) (basisColumn p t zero a)

def corner (p d C : PTm n) := entry p d C (pred d) zero

ipra_subst spliceVector [subst_vertical,subst_basisColumn]
ipra_subst corner [subst_entry]

theorem companion_zero (h : Γ ⊢[PRAAx] companion p d C)
    (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] entry p d C i zero ≐ zero :=
  (companion_at h hi (le_trans (Common.one_le_succ _) (le_of_lt hi))).eqTrans
    (eqb_of_ne (OrderTactics.ne_zero_of_one_le (Common.one_le_succ _)))

private theorem splice_product (C B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] le one t)
    (ha : Γ ⊢[PRAAx] lt a p) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry p N (mul p N N one (splice p N d t C B) (spliceVector p d t a)) i zero ≐
      rem (entry p N (vertical p d t d C zero) i zero +
        entry p N (vertical p d t t (junction p d t) B) i zero * a) p := by
  have u := le_trans Common.one_le_two hp
  refine (mul_at _ _ _ u hi (le_refl one)).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  exact (dot_horizontal_vertical _ _ _ u hn (vertical_lt _ _ _ u hn) hi (le_refl one)).eqTrans
    (congrAdd ((dot_basis _ _ _ u hp hd).eqTrans (Common.mul_one_right _)) (dot_basis _ _ _ u ha ht))

theorem splice_product_top (B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] le one t)
    (ha : Γ ⊢[PRAAx] lt a p) (h : Γ ⊢[PRAAx] rem (corner p d C+a) p ≐ zero)
    (c : Γ ⊢[PRAAx] companion p d C) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry p N (mul p N N one (splice p N d t C B) (spliceVector p d t a)) i zero ≐ zero := by
  have u := le_trans Common.one_le_two hp
  have e := (vertical_top (junction p d t) B u hn hi ht).eqTrans ((junction_at hp hi ht).eqTrans
    (Common.congrEqb (IPRA.add_zero _) (.eqRefl _)))
  refine (splice_product _ _ hp hn hd ht ha (top_index hn hi)).eqTrans
    ((congrAp2 remF (congrAdd (vertical_top _ _ u hn hi hd) (congrMul e (.eqRefl _))) (.eqRefl _)).eqTrans ?_)
  ipra_cases (lt_or_eq_of_le hi) as [s,last] with [u,h,c,hd]
  · have r := eqb_of_ne (.impI ((Common.ne_of_lt s).wk.impE Prf.hyp0.eqSymm))
    exact (congrAp2 remF ((congrAdd (companion_zero c s) (mul_eq_zero_of_left r)).eqTrans
      (IPRA.zero_add _)) (.eqRefl _)).eqTrans (rem_zero_left u)
  have r := succ_inj (last.eqTrans (Common.pos_of_one_le hd))
  ipra_rw [eqb_of_eq last.eqSymm,IPRA.one_mul,r] using [subst_entry]
  exact h

theorem splice_product_bottom (C B : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hn : Γ ⊢[PRAAx] N ≐ d+t) (hd : Γ ⊢[PRAAx] le one d) (ht : Γ ⊢[PRAAx] le one t)
    (ha : Γ ⊢[PRAAx] lt a p) (hi : Γ ⊢[PRAAx] lt i t) :
    Γ ⊢[PRAAx] entry p N (mul p N N one (splice p N d t C B) (spliceVector p d t a)) (d+i) zero ≐
      rem (entry p t B i zero*a) p := by
  have u := le_trans Common.one_le_two hp
  refine (splice_product _ _ hp hn hd ht ha (bottom_index hn hi)).eqTrans (congrAp2 remF ?_ (.eqRefl _))
  exact (congrAdd ((vertical_bottom _ _ u hn hi hd).eqTrans (coef_zero_word u _))
    (congrMul (vertical_bottom _ _ u hn hi ht) (.eqRefl _))).eqTrans (IPRA.zero_add _)

#print axioms splice_product_top
#print axioms splice_product_bottom

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
