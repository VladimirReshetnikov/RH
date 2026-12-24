import IPRADerivations.Foundations.FinitePreorder

/-! # A minimum in a finite total preorder

The scan starts at zero and compares its current index with each new
candidate. A tie retains the earlier index. To use quantifier-free
induction, keep the challenger j fixed throughout the scan. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FiniteMinimum

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {c : PTm 3} {N z j k : PTm n}

private def update (c : PTm 3) : PTm 3 := pick c (var 1) (succ (var 0)) (var 2)

def scan (c : PTm 3) (k z : PTm n) := ap2 (rec2 zero (update c)) k z

def winner (c : PTm 3) (N z : PTm n) := scan c (pred N) z

ipra_subst scan [subst_ap2]
ipra_subst winner [subst_scan,PTm.subst_pred]

theorem scan_zero (c : PTm 3) (z : PTm n) : Γ ⊢[PRAAx] scan c zero z ≐ zero := by
  simpa [scan] using rec2_zero (Γ := Γ) zero (update c) z

theorem scan_succ (c : PTm 3) (k z : PTm n) :
    Γ ⊢[PRAAx] scan c (succ k) z ≐ pick c (scan c k z) (succ k) z := by
  have r := rec2_succ (Γ := Γ) zero (update c) k z
  simp only [update,subst_pick,Syn.subst_var,PTm.subst_succ,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two] at r
  exact r

theorem scan_le (c : PTm 3) (k z : PTm n) : Γ ⊢[PRAAx] le (scan c k z) k := by
  ipra_induct k using [subst_scan,subst_le]
  · exact le_congr (scan_zero c z).eqSymm (.eqRefl _) (le_refl _)
  · ipra_step [ih] using [subst_scan,subst_le]
    exact le_congr (scan_succ c _ _).eqSymm (.eqRefl _)
      (pick_le c _ (le_trans ih (le_succ_self _)))

private theorem advance (h : Γ ⊢[PRAAx] laws c N z) (hk : Γ ⊢[PRAAx] lt (succ k) N)
    (ih : Γ ⊢[PRAAx] le j k ⟶ inst3 c (scan c k z) j z ≐ one)
    (hj : Γ ⊢[PRAAx] le j (succ k)) :
    Γ ⊢[PRAAx] inst3 c (scan c (succ k) z) j z ≐ one := by
  have bound := le_trans (scan_le (Γ := Γ) c k z) (le_succ_self k)
  have prev := lt_of_le_of_lt bound hk
  have curr := lt_of_le_of_lt (pick_le c z bound) hk
  have both := pick_both h prev hk
  refine (congrInst3 c (scan_succ c k z) (.eqRefl j) (.eqRefl z)).eqTrans ?_
  ipra_cases lt_or_eq_of_le hj as [old,last] with [h,prev,curr,hk,ih,both]
  · exact transitive h curr prev (lt_of_lt_of_le old (le_of_lt hk))
      both.andE₁ (ih.impE (Order.le_of_lt_succ old))
  · exact (congrInst3 c (.eqRefl _) last (.eqRefl z)).eqTrans both.andE₂

theorem scan_minimal (j k : PTm n) (h : Γ ⊢[PRAAx] laws c N z) :
    Γ ⊢[PRAAx] lt k N ⟶ le j k ⟶ inst3 c (scan c k z) j z ≐ one := by
  ipra_induct k using [subst_inst3,subst_scan,subst_lt,subst_le]
  · ipra_enter [hk,hj] with [h]
    exact (congrInst3 c (scan_zero c z) (le_antisymm hj (zero_le j)) (.eqRefl z)).eqTrans
      (reflexive h hk)
  · ipra_step [ih] with [h] using [subst_laws,subst_inst3,subst_scan,subst_lt,subst_le]
    ipra_enter [hk,hj] with [h,ih]
    exact advance h hk (ih.impE (lt_of_le_of_lt (le_succ_self _) hk)) hj

theorem winner_lt (c : PTm 3) (z : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (winner c N z) N :=
  lt_of_le_of_lt (scan_le c (pred N) z) (Common.pred_lt (Common.pos_of_one_le hN))

theorem winner_le (h : Γ ⊢[PRAAx] laws c N z) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] inst3 c (winner c N z) j z ≐ one := by
  have hN := lt_of_le_of_lt (zero_le j) hj
  exact ((scan_minimal j (pred N) h).impE (Common.pred_lt
    (Common.pos_of_one_le hN))).impE (Common.le_pred_of_lt hj)

theorem winner_spec (h : Γ ⊢[PRAAx] laws c N z) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] lt (winner c N z) N ⋏ Fm.all (lt (var 0) (Syn.shift N) ⟶
      inst3 c (Syn.shift (winner c N z)) (var 0) (Syn.shift z) ≐ one) := by
  refine .andI (winner_lt c z hN) ?_
  ipra_enter [hj] with [h] using [subst_laws,subst_winner,subst_inst3]
  exact winner_le h hj

#print axioms subst_scan
#print axioms subst_winner
#print axioms scan_zero
#print axioms scan_succ
#print axioms scan_le
#print axioms scan_minimal
#print axioms winner_lt
#print axioms winner_le
#print axioms winner_spec

end LeanProofs.IPRA.Foundations.FiniteMinimum
