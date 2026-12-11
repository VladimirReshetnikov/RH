import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistDyadicIntervalBound

/-!
# Translation of complete periodic window energy

A complete signed-window energy sum uses all residues for the starting
point. Reducing each start modulo the period and rotating one whole
period proves that the energy is independent of the initial offset.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistPeriodicWindowEnergy

open_ipra
open AbsDiff (absd absd_congr)
open DyadicCharacterIntervals (windowAbs shiftedWindow shifted_window_at)
open DyadicCharacterPrefix (window_congr_residue whole_period)
open TwistDyadicIntervalBound (rowEnergy)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private abbrev windowSquare (f g : PTm 2) (s L m x : PTm n) : PTm n :=
  let A := windowAbs (perB f) (perB g) s L (pairT m x)
  A*A

ipra_subst windowSquare [DyadicCharacterIntervals.subst_windowAbs, subst_pairT]

private abbrev squareBody (f g : PTm 2) : PTm 2 :=
  windowSquare f g (var 0) (fstT (var 1)) (fstT (sndT (var 1))) (sndT (sndT (var 1)))

private theorem square_body_at (f g : PTm 2) (i L m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (squareBody f g) i (pairT L (pairT m x)) ≐ windowSquare f g i L m x := by
  simp only [inst2, squareBody, subst_windowSquare, subst_fstT, subst_sndT,
    Syn.subst_var, Matrix.cons_val_zero, Matrix.cons_val_one]
  have tail := snd_pair (Γ := Γ) L (pairT m x)
  ipra_congr (windowSquare f g (var 0) (var 1) (var 2) (var 3) : PTm 4)
    with [.eqRefl i, fst_pair L _, (congrFst tail).eqTrans (fst_pair m x),
      (congrSnd tail).eqTrans (snd_pair m x)] using [subst_windowSquare]

private theorem window_square_residue (f g : PTm 2) (s t L m x : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) (same : Γ ⊢[PRAAx] rem s m ≐ rem t m) :
    Γ ⊢[PRAAx] windowSquare f g s L m x ≐ windowSquare f g t L m x := by
  have a := absd_congr (window_congr_residue f s t L m x hm same)
    (window_congr_residue g s t L m x hm same)
  exact congrMul a a
private abbrev shiftedMagnitude (f g : PTm 2) : PTm 2 :=
  absd (shiftedWindow (perB f)) (shiftedWindow (perB g))

private theorem energy_body_at (f g : PTm 2) (s i L m x : PTm n) :
    let z := shiftedMagnitude f g
    Γ ⊢[PRAAx] inst2 (z*z) i (pairT L (pairT s (pairT m x))) ≐
      windowSquare f g (s+i) L m x := by
  intro z
  have a := absd_congr (shifted_window_at (Γ := Γ) (perB f) i s L (pairT m x))
    (shifted_window_at (perB g) i s L (pairT m x))
  simp only [z, shiftedMagnitude, inst2, absd, PTm.subst_monus, PTm.subst_add, PTm.subst_mul]
  exact congrMul a a

private theorem energy_complete (f g : PTm 2) (s L m x : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] rowEnergy (perB f) (perB g) s L m (pairT m x) ≐
      ap2 (sumF (squareBody f g)) m (pairT L (pairT m x)) := by
  let z := shiftedMagnitude f g
  let params := pairT L (pairT m x)
  have complete : Γ ⊢[PRAAx] ap2 (sumF (z*z)) m (pairT L (pairT s (pairT m x))) ≐
      DyadicCharacterIntervals.window (perB (squareBody f g)) s m (pairT m params) := by
    refine sum_congr_bounded _ _ _ _ m ?_
    ipra_enter [_hi] with [hm] using [params, subst_pairT]
    let S := Syn.shift s
    let L' := Syn.shift L
    let M := Syn.shift m
    let X := Syn.shift x
    let i : PTm (n+1) := var 0
    let Δ := lt i (Syn.shift m) :: Γ.map Fm.shift
    have first := energy_body_at (Γ := Δ) f g S i L' M X
    have residue := (Division.rem_idempotent (x := S+i) hm).eqSymm
    have step := window_square_residue f g (S+i) (rem (S+i) M) L' M X hm residue
    have last := (offPer_at (Γ := Δ) (squareBody f g) i S M (pairT L' (pairT M X))).eqTrans
      (square_body_at f g (rem (S+i) M) L' M X)
    exact first.eqTrans (step.eqTrans last.eqSymm)
  exact complete.eqTrans (whole_period (squareBody f g) s m params hm)

/-- Complete periodic row energy can be estimated at start zero. -/
theorem energy_start_eq (f g : PTm 2) (s L m x : PTm n)
    (hm : Γ ⊢[PRAAx] m ≐ succ (pred m)) :
    Γ ⊢[PRAAx] rowEnergy (perB f) (perB g) s L m (pairT m x) ≐
      rowEnergy (perB f) (perB g) zero L m (pairT m x) :=
  (energy_complete f g s L m x hm).eqTrans (energy_complete f g zero L m x hm).eqSymm

#print axioms energy_start_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistPeriodicWindowEnergy
