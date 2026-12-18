import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylovColumns

/-! # Pairing row and column Krylov sequences -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A B V K i j v : PTm n}

theorem krylov_row_step (A V : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (hi : Γ ⊢[PRAAx] lt (succ i) N) (hj : Γ ⊢[PRAAx] lt j N) :
    let K := krylov p N N A v
    Γ ⊢[PRAAx] entry p N (mul p N N N K V) (succ i) j ≐
      entry p N (mul p N N N (mul p N N N K A) V) i j := by
  refine same_row_entry hp hi (le_of_lt hi) hj ?_
  exact (row_mul _ _ _ _ hp hi).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (krylov_step _ hp hv hi)).eqTrans (row_mul _ _ _ _ hp (le_of_lt hi)).eqSymm)

theorem krylov_column_step (K : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt A (size p N N))
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt (succ j) N) :
    let V := cyclicColumns p N A
    Γ ⊢[PRAAx] entry p N (mul p N N N K V) i (succ j) ≐
      entry p N (mul p N N N (mul p N N N K A) V) i j := by
  have w := (column_mul N N K (cyclicColumns p N A) hp hj).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (cyclicColumns_step hp ha hj)).eqTrans
      ((mul_assoc _ _ _ _ _ _ _ hp).eqSymm.eqTrans (column_mul _ _ _ _ hp (le_of_lt hj)).eqSymm))
  refine (column_at _ _ hp hi).eqSymm.eqTrans (Prf.eqTrans ?_ (column_at _ _ hp hi))
  exact GRH.coef_congr (.eqRefl _) w (.eqRefl _)

def paired (p N A B v : PTm n) := mul p N N N (krylov p N N A v) (cyclicColumns p N B)

ipra_subst paired [subst_mul,subst_krylov,subst_cyclicColumns]

theorem paired_forward (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (hi : Γ ⊢[PRAAx] lt (succ i) N) (hj : Γ ⊢[PRAAx] lt (succ j) N) :
    Γ ⊢[PRAAx] entry p N (paired p N A A v) (succ i) j ≐ entry p N (paired p N A A v) i (succ j) :=
  (krylov_row_step _ _ hp hv hi (le_of_lt hj)).eqTrans (krylov_column_step _ hp ha (le_of_lt hi) hj).eqSymm

theorem paired_backward (hp : Γ ⊢[PRAAx] le two p)
    (hb : Γ ⊢[PRAAx] lt B (size p N N)) (hv : Γ ⊢[PRAAx] lt v (pw p N))
    (e : Γ ⊢[PRAAx] mul p N N N A B ≐ unit p N)
    (hi : Γ ⊢[PRAAx] lt (succ i) N) (hj : Γ ⊢[PRAAx] lt (succ j) N) :
    Γ ⊢[PRAAx] entry p N (paired p N A B v) (succ i) (succ j) ≐ entry p N (paired p N A B v) i j := by
  have u := le_trans Common.one_le_two hp
  refine (krylov_row_step _ _ u hv hi hj).eqTrans ((krylov_column_step _ u hb (le_of_lt hi) hj).eqTrans ?_)
  exact GRH.coef_congr (.eqRefl _)
    (mul_eq _ _ _ _ (mul_restore hp e (krylov_lt _ _ _ _ u)) (.eqRefl _)) (.eqRefl _)

#print axioms paired_forward
#print axioms paired_backward

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
