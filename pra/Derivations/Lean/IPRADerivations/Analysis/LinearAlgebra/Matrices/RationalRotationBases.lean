import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalInducedIsometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPureBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRotationFamily
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicProductBound
import IPRADerivations.Foundations.RepeatedTables

/-! # Local and metric tests for the rotations of a residue box

A family of forms or bases may vary from one box to another. It
suffices that they agree at indices with the same quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 12500

namespace LeanProofs.IPRA.Analysis.RationalBlockProjection

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RepeatedTables (repeatEach repeat_eq subst_repeatEach)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalCyclicAction (invariantFamily subst_invariantFamily subst_preserves
  integralGauges subst_integralGauges)
open RationalDeterminantFamily (regular subst_regular)
open RationalFullRankSolver (blockBases subst_blockBases subst_leftInverse)
open RationalIndependentColumns (isometry_congr)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p F L B i j d f G Z b m s z : PTm n}

def constantRow (F L B i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L * Syn.shift B) ⟶
    (quo (Syn.shift i) (Syn.shift L) ≐ quo (var 0) (Syn.shift L)) ⟶
    entry (Syn.shift F) (Syn.shift i) ≐ entry (Syn.shift F) (var 0))

def constantOnBoxes (F L B : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift L * Syn.shift B) ⟶
    constantRow (Syn.shift F) (Syn.shift L) (Syn.shift B) (var 0))

ipra_subst constantRow [Syn.shift_subst,Syn.subst_shift,subst_entry,quo]
ipra_subst constantOnBoxes [Syn.shift_subst,Syn.subst_shift,subst_constantRow]

theorem constant_at (h : Γ ⊢[PRAAx] constantOnBoxes F L B)
    (hi : Γ ⊢[PRAAx] lt i (L*B)) (hj : Γ ⊢[PRAAx] lt j (L*B))
    (eq : Γ ⊢[PRAAx] quo i L ≐ quo j L) :
    Γ ⊢[PRAAx] entry F i ≐ entry F j := by
  ipra_specialize h at i as row with [hi] using [constantOnBoxes,subst_constantRow]
  ipra_elim row at j with [hj,eq] using [constantRow,subst_entry,quo]

theorem constant_repeat (F L B : PTm n) :
    Γ ⊢[PRAAx] constantOnBoxes (repeatEach F L B) L B := by
  unfold constantOnBoxes constantRow
  ipra_enter [hi,hj,eq] using [subst_repeatEach,subst_entry,quo]
  exact repeat_eq _ hi hj eq

theorem along_move (i : PTm n) (hd : Γ ⊢[PRAAx] le one d)
    (h : Γ ⊢[PRAAx] constantOnBoxes F (pw d f) B) :
    Γ ⊢[PRAAx] along F (move d f B i) (pw d f * B) := by
  unfold along
  ipra_enter [hj] with [h,hd] using [subst_constantOnBoxes,subst_entry,subst_move]
  ipra_scope j sh Δ shifting [i]
  exact constant_at h (move_lt i' hd hj) hj (move_quotient i' hd hj)

theorem rotations_invariant (dim : Γ ⊢[PRAAx] s ≐ pw (succ z) f * B * m)
    (form : Γ ⊢[PRAAx] matEq (blockBases F m (pw (succ z) f * B)) (metricGram G Z b s) s s)
    (h : Γ ⊢[PRAAx] constantOnBoxes F (pw (succ z) f) B) :
    Γ ⊢[PRAAx] invariantFamily G Z (rotations (succ z) f B m) b s f := by
  ipra_rw [dim] at form using [subst_matEq,subst_metricGram]
  ipra_rw [dim] using [subst_invariantFamily]
  unfold invariantFamily
  ipra_enter [hi] with [form,h] using [subst_preserves,subst_rotations,subst_entry,
    subst_constantOnBoxes,subst_matEq,subst_blockBases,subst_metricGram]
  ipra_scope i sh Δ shifting [m,f,B,z]
  have hd := Common.one_le_succ (Γ := Δ) z'
  ipra_rw [rotation_at (succ z') B' m' hi] using [subst_preserves]
  exact isometry_congr (matEq_symm form) (matEq_refl _ _ _)
    (permute_isometry m' (move_range f' B' i hd) (move_distinct B' z' hi) (along_move i hd h))

theorem rotations_gauges (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d)
    (dim : Γ ⊢[PRAAx] s ≐ pw d f * B * m)
    (hg : Γ ⊢[PRAAx] regular F m (pw d f * B))
    (h : Γ ⊢[PRAAx] constantOnBoxes F (pw d f) B) :
    Γ ⊢[PRAAx] integralGauges p (blockBases F m (pw d f * B)) (rotations d f B m) s f := by
  ipra_rw [dim] using [subst_integralGauges]
  unfold integralGauges
  ipra_enter [hi] with [hp,hd,hg,h] using [subst_prime,subst_regular,subst_constantOnBoxes,
    subst_rotations,subst_entry,subst_integralRect,subst_blockBases,subst_matMul,subst_leftInverse]
  ipra_scope i sh Δ shifting [d,m,f,B]
  ipra_rw [rotation_at d' B' m' hi] using [subst_integralRect,subst_matMul]
  exact permute_gauge hp (move_range f' B' i hd) hg (along_move i hd h)

#print axioms rotations_invariant
#print axioms rotations_gauges

end LeanProofs.IPRA.Analysis.RationalBlockProjection
