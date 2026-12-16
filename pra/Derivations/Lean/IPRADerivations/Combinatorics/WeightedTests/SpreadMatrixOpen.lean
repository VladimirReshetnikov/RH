import IPRADerivations.Combinatorics.WeightedTests.SpreadMatrixKernel
import IPRADerivations.Combinatorics.WeightedTests.SpreadPrimeBlocks

/-! # An open row is exactly one with trivial kernels at every width -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open Primes (prime)
open GRH.SpreadMinorUnion (mask)
open GRH.SpreadFixerAbsorption (remainder)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {R Q length : PTm 2} {q m k s t : PTm n}

def nonsingular (R : PTm 2) (q k s t : PTm n) :=
  Fm.all (lt (var 0) (pw (Syn.shift q) (Syn.shift k)) ⟶
    blockImage R (Syn.shift q) (Syn.shift k) (Syn.shift s) (Syn.shift t) (var 0) ≐ zero ⟶
      var 0 ≐ zero)

def openRow (R : PTm 2) (q m s t : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    nonsingular R (Syn.shift q) (var 0) (Syn.shift s) (Syn.shift t))

ipra_subst nonsingular [Syn.shift_subst,Syn.subst_shift]
ipra_subst openRow [Syn.shift_subst,Syn.subst_shift]

def matrixMask (R Q length : PTm 2) := mask (bad (zeroKernel (matrixForm R Q) Q) Q) length

private theorem at_row (R : PTm 2) (k s : PTm n)
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] stable (zeroKernel (matrixForm R Q) Q) q k s (pairT k t) := by
  have h := homogeneous_stable read hq (matrix_homogeneous R (succ s) k read hq)
  have hs : Γ ⊢[PRAAx] lt s (succ s) := le_refl _
  ipra_elim h at s with [hs] using [stableRows,subst_stable,subst_pairT]

theorem matrix_stable (R : PTm 2) (m s : PTm n)
    (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] stableBlocks (zeroKernel (matrixForm R Q) Q) q m s t := by
  unfold stableBlocks
  ipra_enter [_hk] with [read,hq] using [subst_inst2,subst_stable]
  exact at_row _ _ _ read hq

theorem nonsingular_of_trivial (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (h : Γ ⊢[PRAAx] trivial (zeroKernel (matrixForm R Q) Q) q k s (pairT k t)) :
    Γ ⊢[PRAAx] nonsingular R q k s t := by
  unfold nonsingular
  ipra_enter [hv,z] with [read] using [subst_blockImage,subst_inst2]
  have r := h.allOpen
  simp only [Syn.shift,subst_pairT] at r
  exact (r.wk.wk.impE hv).impE (kernel_of_image_zero read z)

theorem trivial_of_nonsingular (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (hq : Γ ⊢[PRAAx] le two q) (h : Γ ⊢[PRAAx] nonsingular R q k s t) :
    Γ ⊢[PRAAx] trivial (zeroKernel (matrixForm R Q) Q) q k s (pairT k t) := by
  unfold trivial
  ipra_enter [hv,z] with [read,hq] using [subst_inst2,subst_pairT]
  exact (h.allOpen.wk.wk.impE hv).impE (image_zero_of_kernel read hq z)

theorem openRow_of_mask (hp : Γ ⊢[PRAAx] prime q)
    (size : Γ ⊢[PRAAx] inst2 length zero t ≐ m) (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (op : Γ ⊢[PRAAx] neg (inst2 (remainder (matrixMask R Q length)) s t ≐ zero)) :
    Γ ⊢[PRAAx] openRow R q m s t := by
  have st := matrix_stable R m s read (le_trans Common.one_le_two hp.andE₁)
  have h := regular_of_open hp size read st op
  unfold openRow
  ipra_enter [hk] with [read] using [subst_inst2,subst_nonsingular]
  exact nonsingular_of_trivial read (h.allOpen.wk.impE hk)

theorem mask_of_openRow (hq : Γ ⊢[PRAAx] le two q)
    (size : Γ ⊢[PRAAx] inst2 length zero t ≐ m) (read : Γ ⊢[PRAAx] inst2 Q zero t ≐ q)
    (h : Γ ⊢[PRAAx] openRow R q m s t) :
    Γ ⊢[PRAAx] inst2 (remainder (matrixMask R Q length)) s t ≐ one := by
  refine open_of_regular size read ?_
  unfold regular
  ipra_enter [hk] with [read,hq] using [subst_inst2,subst_trivial]
  exact trivial_of_nonsingular read hq (h.allOpen.wk.impE hk)

#print axioms openRow_of_mask
#print axioms mask_of_openRow

end LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot
