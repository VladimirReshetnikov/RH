import IPRADerivations.Analysis.Optimization.RationalSquareMaximum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMatrixAlgebra

/-! # A maximal entry in each column of a rational matrix

The search compares squared values. There is no assumption on
the representations of the fractions or on the number of rows.
An actual row index suffices to justify using the maximum. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq rationalLE rationalLE_congr)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_eq_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalOrderLaws (sq_le_zero_implies_eq_zero)
open RationalSquareMaximum (argmax subst_argmax in_range upper)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i j m : PTm n}

def entryAt : PTm 2 := cell (fstT (var 1)) (var 0) (sndT (var 1))

def peak (Y m j : PTm n) := argmax entryAt m (pairT Y j)

ipra_subst peak [subst_argmax,subst_pairT]

theorem entry_at (Y i j : PTm n) :
    Γ ⊢[PRAAx] inst2 entryAt i (pairT Y j) ≐ cell Y i j := by
  ipra_eval! [entryAt,subst_cell]

theorem peak_lt (Y j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt (peak Y m j) m :=
  in_range entryAt (pairT Y j) (le_trans (Common.one_le_succ i) hi)

theorem maximal (Y j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    let p := peak Y m j
    Γ ⊢[PRAAx] rationalLE (multiply (cell Y i j) (cell Y i j))
      (multiply (cell Y p j) (cell Y p j)) := by
  intro p
  have lo := entry_at (Γ := Γ) Y i j
  have hi' := entry_at (Γ := Γ) Y p j
  exact rationalLE_congr (RationalAlgebra.multiply_congr lo lo)
    (RationalAlgebra.multiply_congr hi' hi') (upper entryAt (pairT Y j) hi)

theorem zero_of_peak {Y : PTm n} (hi : Γ ⊢[PRAAx] lt i m)
    (hp : Γ ⊢[PRAAx] rationalEq (cell Y (peak Y m j) j) scalarZero) :
    Γ ⊢[PRAAx] rationalEq (cell Y i j) scalarZero :=
  sq_le_zero_implies_eq_zero
    (rationalLE_congr (.eqRefl _) (multiply_eq_zero_right hp) (maximal Y j hi))

#print axioms entry_at
#print axioms peak_lt
#print axioms maximal
#print axioms zero_of_peak

end LeanProofs.IPRA.Analysis.RationalColumnPeak
