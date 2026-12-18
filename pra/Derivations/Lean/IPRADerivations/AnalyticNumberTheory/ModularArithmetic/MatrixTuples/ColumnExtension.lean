import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.ColumnPrefix

/-! # Extending a frame by one column

A relation involving the new column can be scaled to give last
coefficient one. Subtract it from the last coordinate vector to
obtain a preimage of the new column in the old span. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open SpreadSingular
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A l i u v : PTm n}

theorem short_of_top_zero (hp : Γ ⊢[PRAAx] le two p)
    (hu : Γ ⊢[PRAAx] lt u (pw p (succ i))) (h : Γ ⊢[PRAAx] digit p u i ≐ zero) :
    Γ ⊢[PRAAx] lt u (pw p i) := by
  have a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (succ (Syn.shift i)) ⟶ le (Syn.shift i) (var 0) ⟶
      digit (Syn.shift p) (Syn.shift u) (var 0) ≐ zero) := by
    ipra_enter [lo,hi] with [h] using [subst_digit]
    exact (coef_congr (.eqRefl _) (.eqRefl _) (le_antisymm (Order.le_of_lt_succ lo) hi)).eqTrans h
  exact lt_of_high (le_trans Common.one_le_two hp) hu (le_succ_self _) ((a.allOpen.wk.impE .hyp0).wk.impE .hyp0)

theorem diff_short (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N)
    (hu : Γ ⊢[PRAAx] lt u (pw p (succ i))) (hv : Γ ⊢[PRAAx] lt v (pw p (succ i)))
    (h : Γ ⊢[PRAAx] digit p u i ≐ digit p v i) :
    Γ ⊢[PRAAx] lt (diff p N u v) (pw p i) := by
  have pos := le_trans Common.one_le_two hp
  refine short_of_top_zero hp (diff_lt hp hi hu hv) ((padd_coef p N u (pneg p N v) pos hi).eqTrans ?_)
  exact (congrAp2 remF (congrAdd h (.eqRefl _)) (.eqRefl _)).eqTrans
    ((padd_coef p N v (pneg p N v) pos hi).eqSymm.eqTrans
      ((coef_congr (.eqRefl p) (padd_neg p N pos v) (.eqRefl i)).eqTrans (coef_zero_word pos _)))

theorem act_diff_kernel (u : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (h : Γ ⊢[PRAAx] vanishes p N A l v ≐ one) :
    Γ ⊢[PRAAx] act p N A l (diff p N u v) ≐ act p N A l u := by
  have z := scale_kernel _ _ _ _ _ (monus p one) hp h
  have a : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      digit (Syn.shift p) (Syn.shift (act p N A l (diff p N u v))) (var 0) ≐
      digit (Syn.shift p) (Syn.shift (act p N A l u)) (var 0)) := by
    ipra_enter [hj] with [hp,z] using [subst_act,subst_diff,subst_vanishes,subst_scaleWord,subst_digit]
    refine (act_digit _ _ _ _ _ _ hp hj).eqTrans (Prf.eqTrans ?_ (act_digit _ _ _ _ _ _ hp hj).eqSymm)
    refine (add_row _ _ _ _ _ _ _ hp).eqTrans ?_
    have eq := (read_row _ _ _ _ _ _ z hj).eqTrans (rem_zero (Syn.shift p)).eqSymm
    exact (GRH.rem_add_congr (Common.pos_of_two_le hp) (.eqRefl _) eq).eqTrans
      (congrAp2 remF (add_zero _) (.eqRefl _))
  exact word_ext (le_trans Common.one_le_two hp) (act_lt _ _ _ _ _ hp) (act_lt _ _ _ _ _ hp)
    (a.allOpen.wk.impE .hyp0)

def outsideSpan (p N A l i x : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift p) (Syn.shift i)) ⟶
    neg (act (Syn.shift p) (Syn.shift N) (Syn.shift A) (Syn.shift l) (var 0) ≐ Syn.shift x))

ipra_subst outsideSpan [Syn.subst_shift,Syn.shift_subst,subst_act]

theorem outsideSpan_at {x : PTm n} (h : Γ ⊢[PRAAx] outsideSpan p N A l i x)
    (hu : Γ ⊢[PRAAx] lt u (pw p i)) :
    Γ ⊢[PRAAx] neg (act p N A l u ≐ x) := by
  ipra_elim h at u with [hu] using [outsideSpan,subst_act]

theorem new_column (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] independent p N A l (succ i)) :
    Γ ⊢[PRAAx] outsideSpan p N A l i (column p N A l i) := by
  unfold outsideSpan neg
  ipra_enter [hu,eq] with [hp,hi,h] using [subst_independent,subst_column,subst_act]
  exact outside hp hi h hu eq

theorem extend (hp : Γ ⊢[PRAAx] Primes.prime p) (hi : Γ ⊢[PRAAx] lt i N)
    (h : Γ ⊢[PRAAx] independent p N A l i)
    (no : Γ ⊢[PRAAx] outsideSpan p N A l i (column p N A l i)) :
    Γ ⊢[PRAAx] independent p N A l (succ i) := by
  unfold independent
  ipra_enter [hu,z] with [hp,hi,h,no] using
    [Fermat.subst_prime,subst_independent,subst_outsideSpan,subst_column,subst_vanishes]
  ipra_scope x sh Δ shifting [p,N,i]
  ipra_cases (eq_or_ne (digit p' x i') zero) as [zeroTop,nonzero] with [hp,hi,h,no,hu,z]
  · exact independent_at h (short_of_top_zero hp.andE₁ hu zeroTop) z
  let c := PowerResidue.inv (digit p' x i') p'
  have h₂ := hp.andE₁
  have pos := le_trans Common.one_le_two h₂
  have top := inv_unit h₂ hp nonzero (div_mod_at (Common.pos_of_two_le h₂)).andE₂
  have same := (unit_digit p' N' i' i' h₂ hi).eqTrans ((eqb_of_eq (.eqRefl _)).eqTrans
    (top.eqSymm.eqTrans ((congrAp2 remF (mul_comm _ _) (.eqRefl _)).eqTrans
      (psmul_coef p' N' c x pos hi).eqSymm)))
  have fit := diff_short h₂ hi (unit_short h₂ hi) (psmul_low pos hu hi) same
  have eq := (act_diff_kernel (unitVector p' N' i') h₂
    (scale_kernel _ _ _ _ _ c h₂ z)).eqTrans (act_unit _ _ _ _ _ h₂ hi)
  exact .botE _ ((outsideSpan_at no fit).impE eq)

#print axioms extend
#print axioms new_column

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.ColumnFrames
