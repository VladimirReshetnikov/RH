import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedHessenbergKrylov
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCompanion

/-! # Krylov matrices of transposed companions are Hankel -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d i j A B v : PTm n}

theorem companion_orbit_shift (i v : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (c : Γ ⊢[PRAAx] companion p d (transpose p d d A)) (hj : Γ ⊢[PRAAx] lt (succ j) d) :
    Γ ⊢[PRAAx] entry p d (rowOrbit p d A v (succ i)) j zero ≐
      entry p d (rowOrbit p d A v i) (succ j) zero := by
  ipra_rw [rowOrbit_succ] using [subst_entry]
  exact same_row_entry hp (le_of_lt hj) hj (le_refl one) (companion_shift_rect _ _ hp c hj)

private theorem companion_diagonal (v : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (c : Γ ⊢[PRAAx] companion p d (transpose p d d A)) (hj : Γ ⊢[PRAAx] lt j d)
    (a : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] entry p d (rowOrbit p d A v (monus i j)) j zero ≐
      entry p d (rowOrbit p d A v i) zero zero := by
  ipra_induct_upto j using [subst_entry,subst_rowOrbit]
  · ipra_rw [monus_zero] using [subst_entry,subst_rowOrbit]
  ipra_step [ih,hk] with [hp,c,hj,a] using
    [subst_companion,subst_transpose,subst_entry,subst_rowOrbit]
  ipra_rw [Common.monus_succ_of_lt (le_trans hk a)] at ih using [subst_entry,subst_rowOrbit]
  exact (companion_orbit_shift _ _ hp c (lt_of_le_of_lt hk hj)).eqSymm.eqTrans ih

theorem hankel_entry (hp : Γ ⊢[PRAAx] le one p)
    (c : Γ ⊢[PRAAx] companion p d (transpose p d d A)) (hv : Γ ⊢[PRAAx] lt v (pw p d))
    (hi : Γ ⊢[PRAAx] lt i d) (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] entry p d (krylov p d d A v) i j ≐
      entry p d (rowOrbit p d A v (i+j)) zero zero := by
  have r := companion_diagonal v hp c hj (le_add_left j i)
  ipra_rw [add_monus] at r using [subst_entry,subst_rowOrbit]
  refine (row_at _ hp hi hj).eqSymm.eqTrans ?_
  ipra_rw [krylov_row _ hp hv hi] using [subst_entry]
  exact r

theorem hankel_symmetric (hp : Γ ⊢[PRAAx] le one p)
    (c : Γ ⊢[PRAAx] companion p d (transpose p d d A)) (hv : Γ ⊢[PRAAx] lt v (pw p d)) :
    Γ ⊢[PRAAx] transpose p d d (krylov p d d A v) ≐ krylov p d d A v := by
  refine ext hp (transpose_lt _ _ _ hp) (krylov_lt _ _ _ _ hp) ?_
  unfold agree sameColumn
  ipra_enter [hj,hi] with [hp,c,hv] using [subst_entry,subst_companion,subst_krylov,subst_transpose]
  refine (transpose_at _ hp hi hj).eqTrans ((hankel_entry hp c hv hj hi).eqTrans
    (Prf.eqTrans ?_ (hankel_entry hp c hv hi hj).eqSymm))
  ipra_rw [IPRA.add_comm] using [subst_entry,subst_rowOrbit]

theorem hankel_intertwines (hp : Γ ⊢[PRAAx] le one p)
    (c : Γ ⊢[PRAAx] companion p d (transpose p d d A)) (hv : Γ ⊢[PRAAx] lt v (pw p d)) :
    let M := krylov p d d A v
    Γ ⊢[PRAAx] mul p d d d (transpose p d d A) M ≐ mul p d d d M A := by
  have r := krylov_mul d hp hv (T := A) (A := A) (B := A) (.eqRefl _)
  refine (mul_eq _ _ _ _ (.eqRefl _) (hankel_symmetric hp c hv).eqSymm).eqTrans ?_
  exact (transpose_mul _ _ _ _ _ hp).eqSymm.eqTrans ((transpose_eq _ _ _ r).eqTrans
    ((hankel_symmetric hp c (pullRow_lt _ _ _ _ hp)).eqTrans r.eqSymm))

#print axioms hankel_entry
#print axioms hankel_symmetric
#print axioms hankel_intertwines

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
