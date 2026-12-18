import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRowWords
import IPRADerivations.Core.InductTactics

/-! # Krylov matrices of row orbits over a residue ring

Rows are stored as columns. Thus the successive rows u, u T, …
are computed by iterating the transpose of T. -/

set_option autoImplicit false
set_option maxHeartbeats 570000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p t u i d : PTm n}

private def orbitStep : PTm 3 :=
  let a := fstT (var 2)
  let p := fstT a
  let t := fstT (sndT a)
  mul p t t one (transpose p t t (sndT (sndT a))) (var 1)

def rowOrbit (p t T u i : PTm n) :=
  ap2 (rec2 (sndT (var 0)) orbitStep) i (pairT (pairT p (pairT t T)) u)

def orbitProgram : PTm 2 := ap2 (rec2 (sndT (var 0)) orbitStep) (var 0) (var 1)

def krylov (p d t T u : PTm n) := fromRows orbitProgram p d t (pairT (pairT p (pairT t T)) u)

ipra_subst rowOrbit
ipra_subst krylov [subst_fromRows]

theorem orbitProgram_at (p t T u i : PTm n) :
    Γ ⊢[PRAAx] inst2 orbitProgram i (pairT (pairT p (pairT t T)) u) ≐ rowOrbit p t T u i := by
  unfold rowOrbit
  ipra_eval [orbitProgram]

theorem rowOrbit_zero (p t T u : PTm n) :
    Γ ⊢[PRAAx] rowOrbit p t T u zero ≐ u := by
  ipra_eval [rowOrbit]

theorem rowOrbit_succ (p t T u i : PTm n) :
    Γ ⊢[PRAAx] rowOrbit p t T u (succ i) ≐
      mul p t t one (transpose p t t T) (rowOrbit p t T u i) := by
  unfold rowOrbit
  refine (rec2_succ _ _ _ _).eqTrans ?_
  simp only [orbitStep,one,PTm.subst_succ,PTm.subst_zero,subst_mul,subst_transpose,subst_fstT,subst_sndT,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  ipra_rw [fst_pair,fst_pair,snd_pair,fst_pair,snd_pair] using [subst_mul,subst_transpose]

theorem rowOrbit_lt (T i : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hu : Γ ⊢[PRAAx] lt u (pw p t)) :
    Γ ⊢[PRAAx] lt (rowOrbit p t T u i) (pw p t) := by
  ipra_induct i using [subst_rowOrbit]
  · exact lt_congr (rowOrbit_zero _ _ _ _).eqSymm (.eqRefl _) hu
  ipra_step [_ih] with [hp] using [subst_rowOrbit]
  exact lt_congr (rowOrbit_succ _ _ _ _ _).eqSymm (Common.pw_one _) (mul_lt _ _ _ _ _ hp)

theorem krylov_lt (d t T u : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] lt (krylov p d t T u) (size p d t) := fromRows_lt _ _ _ _ hp

theorem krylov_row (T : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hu : Γ ⊢[PRAAx] lt u (pw p t))
    (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] row p d t (krylov p d t T u) i ≐ rowOrbit p t T u i := by
  have e := orbitProgram_at (Γ := Γ) p t T u i
  exact (fromRows_at _ hp hi (lt_congr e.eqSymm (.eqRefl _) (rowOrbit_lt _ _ hp hu))).eqTrans e

#print axioms krylov_row

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
