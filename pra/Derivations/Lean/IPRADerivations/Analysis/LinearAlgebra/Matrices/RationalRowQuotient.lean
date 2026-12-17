import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRowDifference

/-! # Represent a vector modulo constants on each class by its differences -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalRowLookup

open_ipra

open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (add_congr negative_add add_shuffle)
open RationalArgmin (rationalEq)
open RationalArithmetic (negative)
open RationalBlockMatrices (subMat subst_subMat subMat_at vcatMat_top vcatMat_bot)
open RationalBlockTriangular (zeroMat_at)
open RationalDivision (subtract subtract_self subtract_congr rationalEq_of_eq rationalEq_trans
  rationalEq_symm rationalEq_recode add_zero_right)
open RationalGaussianEmbedding (scalarZero)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {R h s i j k : PTm n}

/-- Each coordinate points to a representative in the last s rows.
Every one of those last rows represents itself. -/
def representatives (R h s : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h + Syn.shift s) ⟶
    le (Syn.shift h) (entry (Syn.shift R) (var 0)) ⋏
    lt (entry (Syn.shift R) (var 0)) (Syn.shift h + Syn.shift s) ⋏
    (le (Syn.shift h) (var 0) ⟶ entry (Syn.shift R) (var 0) ≐ var 0))

def coordinates (R X h k : PTm n) :=
  matSub (subMat X zero zero h k) (rows R X h k) h k

ipra_subst representatives [Syn.subst_shift,Syn.shift_subst,subst_entry]
ipra_subst coordinates [subst_matSub,subst_subMat,subst_rows]

theorem representative (ok : Γ ⊢[PRAAx] representatives R h s)
    (hi : Γ ⊢[PRAAx] lt i (h+s)) :
    Γ ⊢[PRAAx] le h (entry R i) ⋏ lt (entry R i) (h+s) ⋏ (le h i ⟶ entry R i ≐ i) := by
  ipra_elim ok at i with [hi] using [representatives,subst_entry]

theorem coordinates_at (R X : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (coordinates R X h k) i j ≐
      subtract (cell X i j) (cell X (entry R i) j) := by
  have top := (subMat_at X zero zero h k i j hi hj).eqTrans
    (cell_congr (.eqRefl X) (zero_add i) (zero_add j))
  exact (matSub_at _ _ _ _ _ _ hi hj).eqTrans (subtract_congr top (rows_at R X hi hj))

theorem padded_at (X : PTm n) (ok : Γ ⊢[PRAAx] representatives R h s)
    (hi : Γ ⊢[PRAAx] lt i (h+s)) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (pad (coordinates R X h k) h s k) i j ≐
      subtract (cell X i j) (cell X (entry R i) j) := by
  ipra_rcases lt_or_le i h as low | high with [ok,hi,hj]
  · exact (vcatMat_top _ _ _ _ _ _ _ low hj).eqTrans (coordinates_at R X low hj)
  have fix := (representative ok hi).andE₂.andE₂.impE high
  have small : le h i :: Γ ⊢[PRAAx] lt (monus i h) s := by
    have eq := eq_add_of_le high
    ipra_le! with [hi,eq]
  refine (vcatMat_bot _ _ _ _ _ _ _ high hi hj).eqTrans
    ((zeroMat_at _ _ _ _ small hj).eqTrans ?_)
  exact (subtract_self _).eqSymm.eqTrans
    (subtract_congr (.eqRefl _) (cell_congr (.eqRefl X) fix.eqSymm (.eqRefl j)))

theorem cancel_reference (a b c : PTm n) :
    Γ ⊢[PRAAx] rationalEq (subtract (subtract a c) (subtract b c)) (subtract a b) := by
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_recode (subtract a b))
  exact (add_congr (.eqRefl _) (negative_add b (negative c))).eqTrans
    ((add_shuffle _ _ _ _).eqTrans ((add_congr (.eqRefl _) (subtract_self (negative c))).eqTrans
      (add_zero_right _)))

#print axioms coordinates_at
#print axioms padded_at
#print axioms cancel_reference

end LeanProofs.IPRA.Analysis.RationalRowLookup
