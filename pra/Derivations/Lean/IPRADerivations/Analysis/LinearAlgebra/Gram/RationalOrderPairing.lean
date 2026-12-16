import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalCoefficientSymmetry

/-! # Products below the relation degree in a power basis -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_trans rationalEq_of_eq)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat colOfMat_at stdCol subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E h t i j : PTm n}

def powerRow (E h i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ lt (Syn.shift i + var 0) (Syn.shift h) ⟶
    matEq (colOfMat (entry (Syn.shift E) (Syn.shift i)) (var 0) (Syn.shift h))
      (stdCol (Syn.shift h) (Syn.shift i + var 0)) (Syn.shift h) (Syn.shift one))

def powerBasis (E h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift h) ⟶ powerRow (Syn.shift E) (Syn.shift h) (var 0))

ipra_subst powerRow [Syn.shift_subst,Syn.subst_shift,subst_matEq,subst_colOfMat,subst_entry,subst_stdCol]
ipra_subst powerBasis [Syn.shift_subst,Syn.subst_shift,subst_powerRow]

theorem power_entry (pow : Γ ⊢[PRAAx] powerBasis E h)
    (ht : Γ ⊢[PRAAx] lt t h) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h)
    (low : Γ ⊢[PRAAx] lt (i+j) h) :
    Γ ⊢[PRAAx] rationalEq (cell (coefficientPair E t h) i j) (cell (stdCol h (i+j)) t zero) := by
  have row : Γ ⊢[PRAAx] powerRow E h i := by
    ipra_elim pow at i with [hi] using [powerBasis,subst_powerRow]
  have col : Γ ⊢[PRAAx] matEq (colOfMat (entry E i) j h) (stdCol h (i+j)) h one := by
    ipra_elim row at j with [hj,low] using [powerRow,subst_matEq,subst_colOfMat,subst_entry,subst_stdCol]
  exact rationalEq_trans (rationalEq_of_eq ((coefficientPair_at _ _ _ _ _ hi hj).eqTrans
    (colOfMat_at (entry E i) j h t ht).eqSymm)) (matEq_at col ht (le_refl one))

#print axioms power_entry

end LeanProofs.IPRA.Analysis.RationalMetricGraph
