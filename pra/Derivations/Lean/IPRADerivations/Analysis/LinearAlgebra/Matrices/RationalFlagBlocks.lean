import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTailAnnihilator
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSharedTailSystems
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Combining local flag equations along an arbitrary interval

Each new block of A is allowed a correction from earlier columns
of A and may use columns of B up to its own end. A single annihilator
for the initial prefix and the target span works throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalTailSystem

open_ipra
open RationalBlockMatrices (subst_subMat subst_hcatMat)
open RationalBlockTriangular (subst_matNeg)
open RationalBorderedColumns (hcat_vanish)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalLocalLattice (matMul_hcat_right matEq_subMat_zero)
open RationalMatrixAlgebra
open private matEq_subMat_zero_id from IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B L j k d r t h i : PTm n}

ipra_subst solvable [RationalInnerInverse.subst_inImage,system,subst_subMat,subst_matNeg,subst_hcatMat]

def steps (A B d j h k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    let w := Syn.shift j + var 0 * Syn.shift h
    solvable (Syn.shift A) (Syn.shift B) (Syn.shift d) w (Syn.shift h) (w+Syn.shift h))

ipra_subst steps [Syn.shift_subst,Syn.subst_shift,subst_solvable]

theorem step_at (rows : Γ ⊢[PRAAx] steps A B d j h k) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] solvable A B d (j+i*h) h (j+i*h+h) := by
  ipra_elim rows at i with [hi] using [steps,subst_solvable]

theorem kills_prefix (eq : Γ ⊢[PRAAx] kills L A d r) (small : Γ ⊢[PRAAx] le j r) :
    Γ ⊢[PRAAx] kills L A d j := by
  let k := monus r j
  have width := eq_add_of_le small
  ipra_rw [width] at eq using [subst_kills]
  have split := matEq_trans (matMul_congr_right L d d _ (matEq_hcat_subMat (Γ := Γ) A d j k))
    (matMul_hcat_right _ _ _ _ _ _ _)
  have parts := hcat_vanish (matEq_trans (matEq_symm split) eq)
  exact matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (matEq_subMat_zero_id A d j))) parts.andE₁

theorem follow (first : Γ ⊢[PRAAx] kills L A d j)
    (other : Γ ⊢[PRAAx] kills L B d r)
    (rows : Γ ⊢[PRAAx] steps A B d j h t)
    (bound : Γ ⊢[PRAAx] le k t) (room : Γ ⊢[PRAAx] le (j+k*h) r) :
    Γ ⊢[PRAAx] kills L A d (j+k*h) := by
  ipra_binduct_upto k using [subst_kills]
  · ipra_rw [zero_mul h,add_zero j] using [subst_kills]
    exact first
  · ipra_step [ih,hi] with [other,rows,bound,room] using [subst_steps,subst_kills]
    ipra_scope a sh Δ shifting [j,h]
    have w : Δ ⊢[PRAAx] j'+succ a*h' ≐ j'+a*h'+h' := by ipra_ring
    have fit := le_trans (add_le_add_left j' (mul_le_mul_right h' hi)) room
    ipra_rw [w] at fit
    ipra_rw [w] using [subst_kills]
    exact extend_kills (step_at rows (lt_of_lt_of_le hi bound)) ih (kills_prefix other fit)

theorem tail_of_steps (rows : Γ ⊢[PRAAx] steps A B d j h t)
    (bound : Γ ⊢[PRAAx] le k t) :
    Γ ⊢[PRAAx] tailTest A B d j (k*h) := by
  let w := j+k*h
  let L := test (front A d w) (front B d w) d j w
  have base := test_zero (Γ := Γ) (front A d w) (front B d w) d j w
  have fa := matEq_subMat_zero_id (Γ := Γ) A d w
  have fb := matEq_subMat_zero_id (Γ := Γ) B d w
  have pj := matEq_trans (matEq_symm (matEq_subMat_zero_id (front A d w) d j))
    (matEq_trans (matEq_subMat_zero (le_refl d) (le_add_right j (k*h)) fa)
      (matEq_subMat_zero_id A d j))
  have first := matEq_trans (matMul_congr_right L d d j (matEq_symm pj)) base.andE₁
  have other := matEq_trans (matMul_congr_right L d d w (matEq_symm fb)) base.andE₂
  exact of_test (matEq_trans (matMul_congr_right L d d w fa)
    (follow first other rows bound (le_refl w)))

#print axioms tail_of_steps
#print axioms step_at
#print axioms kills_prefix
#print axioms follow

end LeanProofs.IPRA.Analysis.RationalTailSystem
