import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPhaseDyadic

/-! # Sample and phase programs for a dyadic grid

The motion payload supplies the output parameters via R. The
half-period is 2^k. Compute the full length, the separating
displacement and the right column's phase increment from k and
the frequencies, independently of the current sample. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.Analysis.RationalNegacyclic.Dyadic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.CyclicFrequency
  (separate subst_separate dyadic_cover)
open RationalCyclicShift (forward)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {B M F E G X Y T R K : PTm 2} {b m x u j : PTm n}

def half (K : PTm 2) : PTm 2 := pw two (inst2 K zero (var 1))

def length (R K : PTm 2) : PTm 2 :=
  let h := inst2 (half K) zero (inst2 R zero (var 1))
  h+h

def jump (R K F E : PTm 2) : PTm 2 :=
  let read := fun P : PTm 2 => inst2 P zero (inst2 R zero (var 1))
  separate (read (half K)) (succ (read K)) (read F) (read E)

def increment (R K F E : PTm 2) : PTm 2 :=
  inst2 (jump R K F E) zero (var 1)*inst2 E zero (inst2 R zero (var 1))

theorem half_at (K : PTm 2) (x : PTm n) :
    inst2 (half K) zero x = pw two (inst2 K zero x) := by
  change Syn.subst ![zero,x] (half K) = _
  simp only [half,pw,two,one,subst_ap2,subst_inst2,PTm.subst_zero,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_one,Matrix.cons_val_zero]

theorem length_at (K : PTm 2) (read : Γ ⊢[PRAAx] inst2 R zero u ≐ x) :
    let h := pw two (inst2 K zero x)
    Γ ⊢[PRAAx] inst2 (length R K) zero u ≐ h+h := by
  change Γ ⊢[PRAAx] Syn.subst ![zero,u] (length R K) ≐ _
  simp only [length,subst_inst2,PTm.subst_zero,PTm.subst_add,Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [read] using [subst_inst2]
  rw [half_at]
  exact .eqRefl _

theorem jump_at (K F E : PTm 2) (read : Γ ⊢[PRAAx] inst2 R zero u ≐ x) :
    let k := inst2 K zero x
    Γ ⊢[PRAAx] inst2 (jump R K F E) zero u ≐
      separate (pw two k) (succ k) (inst2 F zero x) (inst2 E zero x) := by
  change Γ ⊢[PRAAx] Syn.subst ![zero,u] (jump R K F E) ≐ _
  simp only [jump,subst_separate,subst_inst2,PTm.subst_zero,PTm.subst_succ,
    Syn.subst_var,Matrix.cons_val_one]
  ipra_rw [read] using [subst_inst2,subst_separate]
  rw [half_at]
  exact .eqRefl _

theorem increment_at (K F E : PTm 2) (j : PTm n) (read : Γ ⊢[PRAAx] inst2 R zero u ≐ x) :
    Γ ⊢[PRAAx] inst2 (increment R K F E) j u ≐ inst2 (jump R K F E) zero u*inst2 E zero x := by
  change Γ ⊢[PRAAx] Syn.subst ![j,u] (increment R K F E) ≐ _
  simp only [increment,subst_inst2,PTm.subst_zero,PTm.subst_mul,Syn.subst_var,Matrix.cons_val_one]
  exact congrMul (.eqRefl _) (congrInst2 E (.eqRefl _) read)

def nextSample (R K F E : PTm 2) := forward (length R K) (jump R K F E)

theorem move (read : Γ ⊢[PRAAx] inst2 R zero u ≐ x)
    (rows : Γ ⊢[PRAAx] inst2 B zero x ≐ b) (cols : Γ ⊢[PRAAx] inst2 M zero x ≐ m)
    (diff : Γ ⊢[PRAAx] neg (rem (inst2 F zero x) (inst2 (length R K) zero u) ≐
      rem (inst2 E zero x) (inst2 (length R K) zero u)))
    (base : Γ ⊢[PRAAx] baseAction G X Y T (nextSample R K F E) b m x u j) :
    Γ ⊢[PRAAx] phaseMove G (character X B (half K) M F) (character Y B (half K) M E)
      T (increment R K F E) (nextSample R K F E) b (pw two (inst2 K zero x)) m x u j := by
  have size := length_at K read
  ipra_rw [size] at diff using [neg,rem]
  exact move_dyadic size rows (by rw [half_at]; exact .eqRefl _) cols
    (pw_one_le Common.one_le_two _) (dyadic_cover _) diff (jump_at K F E read)
    (increment_at K F E j read) base

#print axioms length_at
#print axioms jump_at
#print axioms increment_at
#print axioms move

end LeanProofs.IPRA.Analysis.RationalNegacyclic.Dyadic
