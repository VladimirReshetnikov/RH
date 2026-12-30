import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnPeak
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBlockTriangular
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalSquareCancellation

/-! # Strict decrease at a maximum of each column

Compare the error at the index selected in the original column.
The error may have a larger maximum somewhere else. When the two
matrices agree, this local comparison forces every entry to vanish. -/

set_option autoImplicit false
set_option maxHeartbeats 1260000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalColumnPeak

open_ipra

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_congr)
open RationalArgmin (rationalEq rationalLE rationalLE_congr subst_rationalEq subst_rationalLE)
open RationalArithmetic (multiply subst_multiply)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat)
open RationalDivision (rationalEq_of_eq rationalEq_trans multiply_rationalEq_congr)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalSquareCancellation (zero_of_square_comparison)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y W i j m k U L : PTm n}

def decreaseAt (Y W m j U L : PTm n) :=
  let p := peak Y m j
  let y := cell Y p j
  let w := cell W p j
  rationalLE (multiply (multiply w w) U) (multiply (multiply y y) L)

def decreases (Y W m k U L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶ decreaseAt (Syn.shift Y) (Syn.shift W) (Syn.shift m)
    (var 0) (Syn.shift U) (Syn.shift L))

ipra_subst decreaseAt [subst_rationalLE,subst_multiply,subst_cell,subst_peak]
ipra_subst decreases [Syn.shift_subst,Syn.subst_shift,subst_decreaseAt]

theorem at_column (h : Γ ⊢[PRAAx] decreases Y W m k U L) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] decreaseAt Y W m j U L := by
  ipra_elim h at j with [hj] using [decreases,subst_decreaseAt]

theorem cell_zero (wf : Γ ⊢[PRAAx] wellFormedRect Y m k)
    (eq : Γ ⊢[PRAAx] matEq Y W m k) (strict : Γ ⊢[PRAAx] neg (rationalLE U L))
    (h : Γ ⊢[PRAAx] decreaseAt Y W m j U L)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] rationalEq (cell Y i j) scalarZero := by
  have hp := peak_lt Y j hi
  have e := matEq_at eq hp hj
  have sq := multiply_rationalEq_congr e e
  have le := rationalLE_congr (multiply_congr sq.eqSymm (.eqRefl U)) (.eqRefl _) h
  exact zero_of_peak hi (rationalEq_of_eq
    (zero_of_square_comparison le strict (wellFormedRect_at wf hp hj)))

theorem zero_of_decrease (wf : Γ ⊢[PRAAx] wellFormedRect Y m k)
    (eq : Γ ⊢[PRAAx] matEq Y W m k) (strict : Γ ⊢[PRAAx] neg (rationalLE U L))
    (h : Γ ⊢[PRAAx] decreases Y W m k U L) :
    Γ ⊢[PRAAx] matEq Y (zeroMat m k) m k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [wf,eq,strict,h] using [subst_wellFormedRect,subst_matEq,
    subst_rationalLE,subst_decreases,subst_zeroMat,subst_cell,subst_rationalEq]
  exact rationalEq_trans (cell_zero wf eq strict (at_column h hj) hi hj)
    (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj).eqSymm)

#print axioms at_column
#print axioms cell_zero
#print axioms zero_of_decrease

end LeanProofs.IPRA.Analysis.RationalColumnPeak
