import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPowerFit
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowSpaceSums

/-! # A fit on positive powers preserves the kernel

Each positive power has A as a right factor. Its rows lie in the row
space of A, and arbitrary linear combinations retain this property.
The fitted matrix therefore kills every rectangular V killed by A. -/

set_option autoImplicit false
set_option maxHeartbeats 670000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalPowerFit

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalCyclicAction (power_succ commute_power)
open RationalInnerInverse (inRows subst_inRows rows_kill rows_of_factor eachInRows
  subst_eachInRows eachInRows_at inRows_matSum inRows_of_matEq inRows_mul)
open RationalMatrixAlgebra
open RationalMatrixAverages (weighted weighted_at subst_data)
open RationalMatrixScaling (scaleMat_eq_mul_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A V m r : PTm n}

/-- A common row space contains every weighted sum of a list of square matrices. -/
theorem weighted_rows (c : PTm 2) (w : PTm n) {F : PTm 2} {N x B b : PTm n}
    (h : Γ ⊢[PRAAx] eachInRows F N x B b m m) :
    Γ ⊢[PRAAx] inRows B (weighted c F N w x m) b m m := by
  unfold weighted
  apply inRows_matSum
  unfold eachInRows
  ipra_enter [hi] with [h] using [subst_eachInRows, subst_inRows, subst_inst2, subst_data]
  ipra_rw [weighted_at] using [subst_inRows]
  exact inRows_of_matEq (scaleMat_eq_mul_left _ _ _ _) (inRows_mul _ _ (eachInRows_at h hi))

theorem positive_power_rows (A m N : PTm n) :
    Γ ⊢[PRAAx] eachInRows (powers true) N (pairT A m) A m m m := by
  unfold eachInRows
  ipra_enter [_hi] using [subst_inRows, subst_inst2, subst_pairT]
  ipra_rw [positive_at, power_succ] using [subst_inRows]
  exact rows_of_factor (commute_power _ (matEq_refl _ _ _))

theorem positive_fit_rows (G A X m N : PTm n) :
    Γ ⊢[PRAAx] inRows A (fit true G A X m N) m m m :=
  weighted_rows _ _ (positive_power_rows A m N)

theorem positive_fit_kills (G X N : PTm n)
    (h : Γ ⊢[PRAAx] matEq (matMul A V m m r) (zeroMat m r) m r) :
    Γ ⊢[PRAAx] matEq (matMul (fit true G A X m N) V m m r) (zeroMat m r) m r :=
  rows_kill (positive_fit_rows G A X m N) h

#print axioms weighted_rows
#print axioms positive_power_rows
#print axioms positive_fit_rows
#print axioms positive_fit_kills

end LeanProofs.IPRA.Analysis.RationalPowerFit
