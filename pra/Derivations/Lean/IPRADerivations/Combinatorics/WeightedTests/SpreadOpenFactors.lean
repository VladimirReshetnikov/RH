import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Foundations.PowerTactics
import IPRADerivations.Core.ProdLemmas

/-! # Open-cell scale bounds from the individual columns

For the weighted products the common exponent k occurs on both sides.
Only the additional exponent on each column costs a power of the base.
All comparisons remain valid for vanishing column factors. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {s v r : PTm 2} {x t b lo hi R u : PTm n}

def weightedColumn (s r : PTm 2) : PTm 2 :=
  pw (inst2 s (var 0) (sndT (var 1))) (fstT (var 1)+inst2 r (var 0) (sndT (var 1)))

def weightedProduct (s r : PTm 2) (x k t : PTm n) :=
  ap2 (prodF (weightedColumn s r)) t (pairT k x)

def factorBounds (s v r : PTm 2) (x u b lo hi R : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift u) ⟶
    let S := inst2 s (var 0) (Syn.shift x)
    let T := inst2 v (var 0) (Syn.shift x)
    le T (S*pw (Syn.shift b) (Syn.shift lo)) ⋏
      le S (T*pw (Syn.shift b) (Syn.shift hi)) ⋏ le (inst2 r (var 0) (Syn.shift x)) (Syn.shift R))

def columnBounds (s v r : PTm 2) (x t b : PTm n) :=
  factorBounds s v r x t b (num 60*t) (num 46*t) (two*t)

ipra_subst weightedProduct
ipra_subst factorBounds [Syn.subst_shift,Syn.shift_subst]
ipra_subst columnBounds [subst_factorBounds]

theorem weightedColumn_at (s r : PTm 2) (x k u : PTm n) :
    Γ ⊢[PRAAx] inst2 (weightedColumn s r) u (pairT k x) ≐ pw (inst2 s u x) (k+inst2 r u x) := by
  unfold inst2
  simp only [weightedColumn,pw,subst_ap2,PTm.subst_add,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact congrAp2 powF (congrAdd (fst_pair _ _) (congrInst2 r (.eqRefl _) (snd_pair _ _)))
    (congrInst2 s (.eqRefl _) (snd_pair _ _))

theorem weighted_succ (s r : PTm 2) (x k u : PTm n) :
    Γ ⊢[PRAAx] weightedProduct s r x k (succ u) ≐
      weightedProduct s r x k u * pw (inst2 s u x) (k+inst2 r u x) := by
  refine (prod_succ _ _ _).eqTrans (congrMul (.eqRefl _) ?_)
  exact weightedColumn_at _ _ _ _ _

theorem column_scale (k : PTm n) {S T a : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (upper : Γ ⊢[PRAAx] le S (T*pw b hi))
    (cap : Γ ⊢[PRAAx] le a R) :
    Γ ⊢[PRAAx] le (pw S (k+a)*pw T k) (pw T (k+a)*pw S k*pw b (hi*R)) := by
  have paid := le_trans (pw_le_pw a upper)
    (le_congr (by ipra_pow_eq) (.eqRefl _) (mul_le_mul_left (pw T a)
      (pw_le_pw_exp hb (mul_le_mul_left hi cap))))
  exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (mul_le_mul_left (pw (S*T) k) paid)

private theorem factor_step {A B a c e : PTm n}
    (ih : Γ ⊢[PRAAx] le A (B*pw b (e*u))) (h : Γ ⊢[PRAAx] le a (c*pw b e)) :
    Γ ⊢[PRAAx] le (A*a) (B*c*pw b (e*succ u)) :=
  le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul ih h)

theorem factor_product (k : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] factorBounds s v r x u b lo hi R) :
    Γ ⊢[PRAAx] le (ap2 (prodF v) u x) (ap2 (prodF s) u x*pw b (lo*u)) ⋏
      le (ap2 (prodF s) u x) (ap2 (prodF v) u x*pw b (hi*u)) ⋏
      le (weightedProduct s r x k u*pw (ap2 (prodF v) u x) k)
        (weightedProduct v r x k u*pw (ap2 (prodF s) u x) k*pw b (hi*R*u)) := by
  ipra_binduct_upto u using [subst_weightedProduct]
  · unfold weightedProduct
    ipra_rw* [prod_zero,mul_zero,pw_zero,pw_base_one,one_mul]
    exact .andI (le_refl _) (.andI (le_refl _) (le_refl _))
  · ipra_step [ih,hj] with [hb] using [subst_weightedProduct]
    have row := h.allOpen.wk2.impE hj
    have cost := column_scale (Syn.shift k) hb row.andE₂.andE₁ row.andE₂.andE₂
    ipra_rw [weighted_succ s,weighted_succ v,prod_succ s,prod_succ v] using [subst_weightedProduct]
    refine .andI (factor_step ih.andE₁ row.andE₁) (.andI (factor_step ih.andE₂.andE₁ row.andE₂.andE₁) ?_)
    exact le_congr (by ipra_pow_eq) (by ipra_pow_eq) (Common.mul_le_mul ih.andE₂.andE₂ cost)

theorem open_factors (k : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] columnBounds s v r x t b) :
    let S := ap2 (prodF s) t x
    let T := ap2 (prodF v) t x
    let L := weightedProduct s r x k t
    let K := weightedProduct v r x k t
    Γ ⊢[PRAAx] le T (S*pw b (num 60*pw t two)) ⋏
      le S (T*pw b (num 46*pw t two)) ⋏
      le (L*pw T k) (K*pw S k*pw b (num 92*pw t (num 3))) := by
  intro S T L K
  have cube : Γ ⊢[PRAAx] pw t (num 3) ≐ t*t*t := by ipra_pow_eq
  ipra_rw [Common.pw_two t,cube]
  unfold columnBounds at h
  have p := factor_product k hb h
  exact .andI (le_congr (.eqRefl _) (by ipra_pow_eq) p.andE₁)
    (.andI (le_congr (.eqRefl _) (by ipra_pow_eq) p.andE₂.andE₁)
      (le_congr (.eqRefl _) (by ipra_pow_eq) p.andE₂.andE₂))

#print axioms factor_product
#print axioms open_factors

end LeanProofs.IPRA.Combinatorics.WeightedTests.Fibers.Frame
