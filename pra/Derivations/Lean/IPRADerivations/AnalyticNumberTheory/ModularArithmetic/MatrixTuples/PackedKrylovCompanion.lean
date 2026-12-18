import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKrylov
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCyclicChart

/-! # A companion row orbit gives the scalar matrix with prescribed first row -/

set_option autoImplicit false
set_option maxHeartbeats 580000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t d T B A u i z a : PTm n} {S : PTm 2}

theorem commutes_orbit (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] companion p d B)
    (e : Γ ⊢[PRAAx] commutes p d B A) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] row p d d A i ≐ rowOrbit p d B (row p d d A zero) i := by
  ipra_induct_upto i using [subst_row,subst_rowOrbit]
  · exact (rowOrbit_zero _ _ _ _).eqSymm
  ipra_step [ih,hj] with [hp,h,e,hi] using [subst_row,subst_rowOrbit,subst_companion,subst_commutes]
  exact (commutes_next hp h e (lt_of_le_of_lt hj hi)).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) ih).eqTrans (rowOrbit_succ _ _ _ _ _).eqSymm)

theorem commutes_krylov (hp : Γ ⊢[PRAAx] le one p) (h : Γ ⊢[PRAAx] companion p d B)
    (ha : Γ ⊢[PRAAx] lt A (size p d d)) (e : Γ ⊢[PRAAx] commutes p d B A) :
    Γ ⊢[PRAAx] A ≐ krylov p d d B (row p d d A zero) := by
  refine ext_rows hp ha (krylov_lt _ _ _ _ hp) ?_
  unfold agreeRows
  ipra_enter [hi] with [hp,h,e] using [subst_row,subst_krylov,subst_companion,subst_commutes]
  exact (commutes_orbit hp h e hi).eqTrans (krylov_row _ hp (row_lt _ _ _ _ hp) hi).eqSymm

theorem krylov_scalar (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (ha : Γ ⊢[PRAAx] lt a (pw p d)) :
    Γ ⊢[PRAAx] krylov p d d B a ≐ inst2 S a z := by
  have e := rowChart_at hc ha
  refine .eqSymm ((commutes_krylov hp hc.andE₁ e.andE₁ e.andE₂.andE₁).eqTrans ?_)
  ipra_rw [e.andE₂.andE₂] using [subst_krylov]

theorem krylov_mul_scalar (hp : Γ ⊢[PRAAx] le one p) (hc : Γ ⊢[PRAAx] rowChart S p d B z)
    (hu : Γ ⊢[PRAAx] lt u (pw p t)) (e : Γ ⊢[PRAAx] mul p t t d T A ≐ mul p t d d A B) :
    Γ ⊢[PRAAx] mul p d t d (krylov p d t T u) A ≐ inst2 S (pullRow p t d A u) z :=
  (krylov_mul _ hp hu e).eqTrans (krylov_scalar hp hc (pullRow_lt _ _ _ _ hp))

#print axioms krylov_mul_scalar

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
