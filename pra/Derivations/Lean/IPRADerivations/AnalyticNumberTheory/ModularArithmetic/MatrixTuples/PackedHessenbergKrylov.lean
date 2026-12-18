import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHessenberg
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylov

/-! # A lower Hessenberg matrix has a unitriangular Krylov basis

Starting at the first coordinate row, the pivot advances by one
at each multiplication. The rows remain independent regardless
of the last row of the given matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d T i j A B : PTm n}

def cyclicRows (p d T : PTm n) := krylov p d d T (row p d d (unit p d) zero)

ipra_subst cyclicRows [subst_krylov,subst_row,subst_unit]

theorem same_row_entry {m l a b : PTm n} (hp : Γ ⊢[PRAAx] le one p)
    (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b l) (hj : Γ ⊢[PRAAx] lt j d)
    (e : Γ ⊢[PRAAx] row p m d A a ≐ row p l d B b) :
    Γ ⊢[PRAAx] entry p m A a j ≐ entry p l B b j := by
  refine (row_at _ hp ha hj).eqSymm.eqTrans (Prf.eqTrans ?_ (row_at _ hp hb hj))
  ipra_rw [e] using [subst_entry]

theorem cyclicRows_lt (d T : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (cyclicRows p d T) (size p d d) := krylov_lt _ _ _ _ hp

theorem cyclicRows_start (T : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] row p d d (cyclicRows p d T) zero ≐ row p d d (unit p d) zero :=
  (krylov_row _ hp (row_lt _ _ _ _ hp) hd).eqTrans (rowOrbit_zero _ _ _ _)

theorem cyclicRows_step (T : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (hi : Γ ⊢[PRAAx] lt (succ i) d) :
    Γ ⊢[PRAAx] row p d d (cyclicRows p d T) (succ i) ≐
      row p d d (mul p d d d (cyclicRows p d T) T) i := by
  refine (krylov_row _ hp (row_lt _ _ _ _ hp) hi).eqTrans ((rowOrbit_succ _ _ _ _ _).eqTrans ?_)
  exact (mul_eq _ _ _ _ (.eqRefl _) (krylov_row _ hp (row_lt _ _ _ _ hp) (le_of_lt hi)).eqSymm).eqTrans
    (row_mul _ _ _ _ hp (le_of_lt hi)).eqSymm

theorem cyclicRows_pivot (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] hessenberg p d T)
    (hi : Γ ⊢[PRAAx] lt i d) : Γ ⊢[PRAAx] lowerPivot p d (cyclicRows p d T) i ≐ one := by
  have a := le_trans Common.one_le_two hp
  have hd : Γ ⊢[PRAAx] lt zero d := lt_of_le_of_lt (zero_le _) hi
  ipra_induct_upto i using [subst_lowerPivot,subst_cyclicRows]
  · refine lowerPivot_intro hd ?_
    unfold pivotDigits
    ipra_enter [hj,_hj] with [a,hd,hp] using [subst_entry,subst_cyclicRows]
    exact (same_row_entry a hd hd hj (cyclicRows_start _ a hd)).eqTrans (unit_at hp hd hj)
  ipra_step [ih,hk] with [hi,a,h] using [subst_lowerPivot,subst_cyclicRows,subst_hessenberg]
  have b := lt_of_le_of_lt hk hi
  refine lowerPivot_intro b ?_
  unfold pivotDigits
  ipra_enter [hj,kj] with [ih,b,a,h] using [subst_entry,subst_lowerPivot,subst_cyclicRows,subst_hessenberg]
  exact (same_row_entry a b (le_of_lt b) hj (cyclicRows_step _ a b)).eqTrans
    (hessenberg_step a h ih kj hj)

theorem cyclicRows_lower (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] hessenberg p d T) :
    Γ ⊢[PRAAx] unitLower p d (cyclicRows p d T) := by
  unfold unitLower lowerColumn
  ipra_enter [hj,ij] with [hp,h] using [subst_entry,subst_cyclicRows,subst_hessenberg]
  exact lowerPivot_at (cyclicRows_pivot hp h (lt_of_le_of_lt ij hj)) ij hj

theorem cyclicRows_frame (hp : Γ ⊢[PRAAx] le two p) (h : Γ ⊢[PRAAx] hessenberg p d T) :
    Γ ⊢[PRAAx] frameTest p d d (cyclicRows p d T) ≐ one :=
  unitLower_frame (le_trans Common.one_le_two hp) (cyclicRows_lower hp h)

#print axioms cyclicRows_step
#print axioms cyclicRows_lower
#print axioms cyclicRows_frame

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
