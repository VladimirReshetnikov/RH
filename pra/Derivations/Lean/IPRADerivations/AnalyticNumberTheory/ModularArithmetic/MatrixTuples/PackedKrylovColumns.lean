import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedShearProduct

/-! # The ordered Krylov family starting at the first column -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N A K i j v : PTm n}

def cyclicColumns (p N A : PTm n) :=
  transpose p N N (cyclicRows p N (transpose p N N A))

ipra_subst cyclicColumns [subst_transpose,subst_cyclicRows]

theorem cyclicColumns_lt (N A : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (cyclicColumns p N A) (size p N N) := transpose_lt _ _ _ hp

theorem cyclicColumns_first (A : PTm n) (hp : Γ ⊢[PRAAx] le two p) (hn : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] fixesFirst p N (cyclicColumns p N A) := by
  have u := le_trans Common.one_le_two hp
  unfold fixesFirst
  ipra_enter [hi] with [hp,u,hn] using [subst_entry,subst_cyclicColumns]
  refine (transpose_at _ u hi hn).eqTrans ((same_row_entry u hn hn hi
    (cyclicRows_start _ u hn)).eqTrans ?_)
  exact (unit_at hp hn hi).eqTrans
    (Permutation.eqb_swap (.impI (.impI (Prf.hyp1.impE Prf.hyp0.eqSymm))) (.impI Prf.hyp0.eqSymm))

theorem cyclicColumns_step (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt A (size p N N)) (hj : Γ ⊢[PRAAx] lt (succ j) N) :
    Γ ⊢[PRAAx] column p N (cyclicColumns p N A) (succ j) ≐
      mul p N N one A (column p N (cyclicColumns p N A) j) := by
  refine (cyclicRows_step _ hp hj).eqTrans ((row_mul _ _ _ _ hp (le_of_lt hj)).eqTrans ?_)
  exact mul_eq _ _ _ _ (transpose_transpose hp ha) (.eqRefl _)

theorem krylov_step (A : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hv : Γ ⊢[PRAAx] lt v (pw p N)) (hi : Γ ⊢[PRAAx] lt (succ i) N) :
    Γ ⊢[PRAAx] row p N N (krylov p N N A v) (succ i) ≐
      row p N N (mul p N N N (krylov p N N A v) A) i :=
  (krylov_row _ hp hv hi).eqTrans ((rowOrbit_succ _ _ _ _ _).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) (krylov_row _ hp hv (le_of_lt hi)).eqSymm).eqTrans
      (row_mul _ _ _ _ hp (le_of_lt hi)).eqSymm))

theorem first_cyclic (K A : PTm n) (hp : Γ ⊢[PRAAx] le two p)
    (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] entry p N (mul p N N N K (cyclicColumns p N A)) i zero ≐ entry p N K i zero :=
  first_product _ hp (cyclicColumns_first _ hp (le_trans (Common.one_le_succ _) hi)) hi

#print axioms cyclicColumns_first
#print axioms cyclicColumns_step
#print axioms krylov_step

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
