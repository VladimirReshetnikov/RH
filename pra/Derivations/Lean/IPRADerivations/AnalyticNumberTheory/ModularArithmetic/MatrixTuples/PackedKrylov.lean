import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRowOrbit

/-! # Intertwiners preserve row orbits and Krylov matrices -/

set_option autoImplicit false
set_option maxHeartbeats 660000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t d T B A u : PTm n}

def pullRow (p t d A u : PTm n) := mul p d t one (transpose p t d A) u

ipra_subst pullRow [subst_mul,subst_transpose]

theorem pullRow_lt (t d A u : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (pullRow p t d A u) (pw p d) :=
  lt_congr (.eqRefl _) (Common.pw_one _) (mul_lt _ _ _ _ _ hp)

theorem pullRow_mul (t l d A C u : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] pullRow p t d (mul p t l d A C) u ≐ pullRow p l d C (pullRow p t l A u) :=
  (mul_eq _ _ _ _ (transpose_mul _ _ _ _ _ hp) (.eqRefl _)).eqTrans (mul_assoc _ _ _ _ _ _ _ hp)

theorem pullRow_intertwines (u : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (e : Γ ⊢[PRAAx] mul p t t d T A ≐ mul p t d d A B) :
    Γ ⊢[PRAAx] pullRow p t d A (pullRow p t t T u) ≐ pullRow p d d B (pullRow p t d A u) :=
  (pullRow_mul _ _ _ _ _ _ hp).eqSymm.eqTrans
    ((mul_eq _ _ _ _ (transpose_eq _ _ _ e) (.eqRefl _)).eqTrans (pullRow_mul _ _ _ _ _ _ hp))

theorem pullRow_orbit (u i : PTm n) (hp : Γ ⊢[PRAAx] le one p)
    (e : Γ ⊢[PRAAx] mul p t t d T A ≐ mul p t d d A B) :
    Γ ⊢[PRAAx] pullRow p t d A (rowOrbit p t T u i) ≐ rowOrbit p d B (pullRow p t d A u) i := by
  ipra_induct i using [subst_pullRow,subst_rowOrbit]
  · exact (mul_eq _ _ _ _ (.eqRefl _) (rowOrbit_zero _ _ _ _)).eqTrans (rowOrbit_zero _ _ _ _).eqSymm
  ipra_step [ih] with [hp,e] using [subst_rowOrbit,subst_pullRow,subst_mul]
  exact (mul_eq _ _ _ _ (.eqRefl _) (rowOrbit_succ _ _ _ _ _)).eqTrans
    ((pullRow_intertwines _ hp e).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) ih).eqTrans
      (rowOrbit_succ _ _ _ _ _).eqSymm))

theorem krylov_mul (k : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hu : Γ ⊢[PRAAx] lt u (pw p t))
    (e : Γ ⊢[PRAAx] mul p t t d T A ≐ mul p t d d A B) :
    Γ ⊢[PRAAx] mul p k t d (krylov p k t T u) A ≐ krylov p k d B (pullRow p t d A u) := by
  refine ext_rows hp (mul_lt _ _ _ _ _ hp) (krylov_lt _ _ _ _ hp) ?_
  unfold agreeRows
  ipra_enter [hi] with [hp,hu,e] using [subst_row,subst_mul,subst_krylov,subst_pullRow]
  exact (row_mul _ _ _ _ hp hi).eqTrans ((mul_eq _ _ _ _ (.eqRefl _) (krylov_row _ hp hu hi)).eqTrans
    ((pullRow_orbit _ _ hp e).eqTrans (krylov_row _ hp (pullRow_lt _ _ _ _ hp) hi).eqSymm))

theorem rowOrbit_vanishes (t T i : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] rowOrbit p t T zero i ≐ zero := by
  ipra_induct i using [subst_rowOrbit]
  · exact rowOrbit_zero _ _ _ _
  ipra_step [ih] with [hp] using [subst_rowOrbit]
  exact (rowOrbit_succ _ _ _ _ _).eqTrans
    ((mul_eq _ _ _ _ (.eqRefl _) ih).eqTrans (mul_zero _ _ _ _ hp))

theorem krylov_zero (k t T : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] krylov p k t T zero ≐ zero := by
  refine ext_rows hp (krylov_lt _ _ _ _ hp) (zero_lt _ _ hp) ?_
  unfold agreeRows
  ipra_enter [hi] with [hp] using [subst_row,subst_krylov]
  exact (krylov_row _ hp (pw_one_le hp _) hi).eqTrans
    ((rowOrbit_vanishes _ _ _ hp).eqTrans (row_zero _ hp hi).eqSymm)

theorem krylov_mul_zero (k : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hu : Γ ⊢[PRAAx] lt u (pw p t))
    (e : Γ ⊢[PRAAx] mul p t t d T A ≐ mul p t d d A B) (a : Γ ⊢[PRAAx] pullRow p t d A u ≐ zero) :
    Γ ⊢[PRAAx] mul p k t d (krylov p k t T u) A ≐ zero := by
  refine (krylov_mul _ hp hu e).eqTrans ?_
  ipra_rw [a] using [subst_krylov]
  exact krylov_zero _ _ _ hp

#print axioms krylov_mul
#print axioms krylov_mul_zero

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
