import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePowers
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPivotElimination
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNilpotentClearing

/-!
# A finite cutoff for depth in a lattice filtration

If W^d has every entry divisible by p, depth nd for X forces every
entry of X to have valuation at least n. Taking n larger than all
numerator valuations detects even a singular nonzero matrix.
-/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 11000

namespace LeanProofs.IPRA.Analysis.RationalLatticeDivisibility

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalDivision (rationalEq_trans rationalEq_of_eq rationalEq_symm)
open RationalLocalModuleLength (subModLattice_factor)
open RationalMatrixAlgebra
open RationalMatrixValuation (bound subst_bound cell_bound nilpotentAt of_equal integral_left power_bound)
open private rationalEq_zero_of_not_nonzero from
  IPRADerivations.Analysis.LinearAlgebra.Local.RationalPivotElimination
open RationalPrimeValuation (nonzero value subst_value)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p m W X r d i j : PTm n}

private def entryBody : PTm 2 :=
  (value (fstT (var 1)) (cell (fstT (sndT (var 1))) (sndT (sndT (var 1))) (var 0))).pos

def rowSum (p X i m : PTm n) := ap2 (sumF entryBody) m (pairT p (pairT X i))
ipra_subst rowSum

private def rowBody : PTm 2 :=
  rowSum (fstT (var 1)) (fstT (sndT (var 1))) (var 0) (sndT (sndT (var 1)))

def height (p X m : PTm n) := succ (ap2 (sumF rowBody) m (pairT p (pairT X m)))
ipra_subst height

private theorem entry_at (p X i j : PTm n) :
    Γ ⊢[PRAAx] inst2 entryBody j (pairT p (pairT X i)) ≐ (value p (cell X i j)).pos := by
  ipra_eval [entryBody,subst_value,subst_cell]

private theorem row_at (p X i m : PTm n) :
    Γ ⊢[PRAAx] inst2 rowBody i (pairT p (pairT X m)) ≐ rowSum p X i m := by
  ipra_eval [rowBody,subst_rowSum]

theorem below_height (p X : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] lt (value p (cell X i j)).pos (height p X m) := by
  have a := le_congr (entry_at p X i j) (.eqRefl _) (term_le_sum entryBody (x := pairT p (pairT X i)) hj)
  have b := le_congr (row_at p X i m) (.eqRefl _) (term_le_sum rowBody (x := pairT p (pairT X m)) hi)
  exact Order.lt_succ_of_le (le_trans a b)

private theorem zero_entry (h : Γ ⊢[PRAAx] bound p X m m (ZT.ofNat (height p X m)))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell X i j) (cell (zeroMat m m) i j) := by
  refine rationalEq_trans (rationalEq_zero_of_not_nonzero (.impI ?_))
    (rationalEq_symm (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj)))
  have high := (cell_bound h hi hj).wk.impE Prf.hyp0
  refine le_lt_absurd _ ?_ (below_height p X hi hj).wk
  exact le_trans (le_add_right _ _) (le_congr (.eqRefl _) (add_zero _) high)

theorem zero_of_height (h : Γ ⊢[PRAAx] bound p X m m (ZT.ofNat (height p X m))) :
    Γ ⊢[PRAAx] matEq X (zeroMat m m) m m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_rationalEq,subst_cell,subst_zeroMat,
    subst_bound,ZT.subst_ofNat,subst_height]
  exact zero_entry h hi hj

theorem depth_bound (hp : Γ ⊢[PRAAx] prime p) (w : Γ ⊢[PRAAx] basis p W m)
    (nil : Γ ⊢[PRAAx] nilpotentAt p W m d) (b : Γ ⊢[PRAAx] depth p W m X (r*d)) :
    Γ ⊢[PRAAx] bound p X m m (ZT.ofNat r) := by
  have z := (power_basis (r*d) hp w).andE₁
  have a := subModLattice_factor (B₁ := X) hp z.andE₁ z.andE₂
  exact of_equal hp a (integral_left hp b (power_bound r hp nil))

theorem zero_of_depth (hp : Γ ⊢[PRAAx] prime p) (w : Γ ⊢[PRAAx] basis p W m)
    (nil : Γ ⊢[PRAAx] nilpotentAt p W m d)
    (b : Γ ⊢[PRAAx] depth p W m X (height p X m*d)) :
    Γ ⊢[PRAAx] matEq X (zeroMat m m) m m :=
  zero_of_height (depth_bound hp w nil b)

#print axioms below_height
#print axioms zero_of_depth

end LeanProofs.IPRA.Analysis.RationalLatticeDivisibility
