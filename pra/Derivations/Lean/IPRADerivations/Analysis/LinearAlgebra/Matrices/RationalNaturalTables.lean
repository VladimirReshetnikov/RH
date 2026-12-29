import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.TableLookupTactic

/-! # Rational matrices specified by rows or columns of natural counts

The reader f takes a position and the common data for its row or column.
The reader d computes those data from a row or column index and a parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalMatrixAlgebra

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open RationalSignedInteger (natCode subst_natCode natCode_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {M N i j : PTm n}

def naturalRows (f d : PTm 2) (M N x : PTm n) :=
  table (natCode (inst2 f (var 1) (inst2 d (var 0) (var 2)))) M N x

def naturalColumns (f d : PTm 2) (M N x : PTm n) :=
  table (natCode (inst2 f (var 0) (inst2 d (var 1) (var 2)))) M N x

ipra_subst naturalRows [subst_table]
ipra_subst naturalColumns [subst_table]

theorem naturalRows_at (f d : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (naturalRows f d M N x) i j ≐ natCode (inst2 f j (inst2 d i x)) := by
  ipra_table hi hj [subst_natCode,subst_inst2]

theorem naturalColumns_at (f d : PTm 2) (x : PTm n) (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] cell (naturalColumns f d M N x) i j ≐ natCode (inst2 f i (inst2 d j x)) := by
  ipra_table hi hj [subst_natCode,subst_inst2]

theorem naturalRows_read (f : PTm 2) (N : PTm n) {d : PTm 2} {x y : PTm n}
    (hi : Γ ⊢[PRAAx] lt i M) (data : Γ ⊢[PRAAx] inst2 d i x ≐ y) :
    Γ ⊢[PRAAx] naturalRow f (naturalRows f d M N x) N i y := by
  unfold naturalRow
  ipra_enter [hj] with [hi,data] using [subst_naturalRows,subst_inst2,subst_cell,subst_natCode]
  exact (naturalRows_at _ _ _ hi hj).eqTrans (natCode_congr (congrInst2 _ (.eqRefl _) data))

theorem naturalColumns_read (f : PTm 2) (M : PTm n) {d : PTm 2} {x y : PTm n}
    (hj : Γ ⊢[PRAAx] lt j N) (data : Γ ⊢[PRAAx] inst2 d j x ≐ y) :
    Γ ⊢[PRAAx] naturalColumn f (naturalColumns f d M N x) M j y := by
  unfold naturalColumn
  ipra_enter [hi] with [hj,data] using [subst_naturalColumns,subst_inst2,subst_cell,subst_natCode]
  exact (naturalColumns_at _ _ _ hi hj).eqTrans (natCode_congr (congrInst2 _ (.eqRefl _) data))

#print axioms naturalRows_at
#print axioms naturalColumns_at
#print axioms naturalRows_read
#print axioms naturalColumns_read

end LeanProofs.IPRA.Analysis.RationalMatrixAlgebra
