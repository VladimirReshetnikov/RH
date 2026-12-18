import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovPair

/-! # A forward Krylov test determines the first column of a row orbit -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A v i j : PTm n}

theorem paired_forward_diagonal (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] entry p N (paired p N A A v) (monus i j) j ≐ entry p N (paired p N A A v) i zero := by
  ipra_induct_upto j using [subst_entry,subst_paired]
  · ipra_rw [monus_zero] using [subst_entry]
  ipra_step [ih,hk] with [hp,ha,hv,hi,hj] using [subst_size,subst_entry,subst_paired]
  have a := le_trans hk hj
  have r := Common.monus_succ_of_lt a
  have l := lt_congr r (.eqRefl _) (lt_of_le_of_lt (Common.monus_le_self _ _) hi)
  ipra_rw [r] at ih using [subst_entry]
  exact (paired_forward hp ha hv l (lt_of_le_of_lt a hi)).eqSymm.eqTrans ih

theorem krylov_first_entry (hp : Γ ⊢[PRAAx] le two p)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry p N (krylov p N N A v) i zero ≐
      entry p N (row p N N (paired p N A A v) zero) i zero := by
  have u := le_trans Common.one_le_two hp
  have r := paired_forward_diagonal u ha hv hi (le_refl i)
  ipra_rw [monus_self] at r using [subst_entry]
  exact (first_cyclic _ _ hp hi).eqSymm.eqTrans (r.eqSymm.eqTrans
    (row_at _ u (le_trans (Common.one_le_succ _) hi) hi).eqSymm)

theorem paired_first (hp : Γ ⊢[PRAAx] le one p) (hn : Γ ⊢[PRAAx] le one N)
    (hv : Γ ⊢[PRAAx] lt v (pw p N)) (A : PTm n) :
    Γ ⊢[PRAAx] row p N N (paired p N A A v) zero ≐ mul p N N one (transpose p N N (cyclicColumns p N A)) v :=
  (row_mul _ _ _ _ hp hn).eqTrans (mul_eq _ _ _ _ (.eqRefl _)
    ((krylov_row _ hp hv hn).eqTrans (rowOrbit_zero _ _ _ _)))

theorem krylov_fixesFirst (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (e : Γ ⊢[PRAAx] mul p N N one (transpose p N N (cyclicColumns p N A)) v ≐
      column p N (unit p N) zero) :
    Γ ⊢[PRAAx] fixesFirst p N (krylov p N N A v) := by
  have u := le_trans Common.one_le_two hp
  have r := (paired_first u hn hv A).eqTrans e
  unfold fixesFirst
  ipra_enter [hi] with [hp,u,hn,ha,hv,r] using
    [subst_size,subst_entry,subst_krylov,subst_row,subst_paired,subst_column,subst_unit]
  refine (krylov_first_entry hp ha hv hi).eqTrans ?_
  exact (GRH.coef_congr (.eqRefl _) r (.eqRefl _)).eqTrans
    ((column_at _ _ u hi).eqTrans (unit_at hp hi hn))

#print axioms krylov_fixesFirst

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
