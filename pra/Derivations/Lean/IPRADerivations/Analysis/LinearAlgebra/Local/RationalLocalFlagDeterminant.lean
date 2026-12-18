import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagRows
import IPRADerivations.Analysis.RationalArithmetic.ProportionalProducts
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ProductValues

/-! # Determinant of the selected rows

Only the diagonal and the cells below it matter after adapting to
the flag. The change of basis contributes a local unit. -/

set_option autoImplicit false
set_option maxHeartbeats 120000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_associative multiply_commutative multiply_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_trans rationalEq_symm
  rationalEq_multiply_congr rationalEq_recode multiply_one_left multiply_zero_right divide_of_product)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant product_zero product_succ)
open RationalTriangularDeterminant (upperTriangular upperTriangularRow upper_triangular_determinant
  diagCellBody diagonalProduct subst_diagonalProduct)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E U V G m i j S C A B : PTm n}

def diagonalRelation (A S B m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    rationalEq (cell (Syn.shift A) (var 0) (var 0))
      (multiply (cell (Syn.shift S) (var 0) (var 0)) (cell (Syn.shift B) (var 0) (var 0))))

ipra_subst diagonalRelation [subst_rationalEq,subst_multiply,subst_cell,Syn.subst_shift,Syn.shift_subst]

private theorem diag_step (A i : PTm n) :
    Γ ⊢[PRAAx] diagonalProduct A (succ i) ≐ multiply (diagonalProduct A i) (cell A i i) := by
  simpa only [diagonalProduct,diagCellBody,inst2,subst_cell,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one] using product_succ (Γ := Γ) diagCellBody i A

private theorem exchange (a b c d : PTm n) :
    Γ ⊢[PRAAx] multiply (multiply a b) (multiply c d) ≐ multiply (multiply a c) (multiply b d) :=
  (multiply_associative a b _).eqTrans ((multiply_congr (.eqRefl _) (
    (multiply_associative b c d).eqSymm.eqTrans ((multiply_congr (multiply_commutative b c)
      (.eqRefl _)).eqTrans (multiply_associative c b d)))).eqTrans (multiply_associative a c _).eqSymm)

theorem diagonal_relation (h : Γ ⊢[PRAAx] diagonalRelation A S B m) :
    Γ ⊢[PRAAx] rationalEq (diagonalProduct A m)
      (multiply (diagonalProduct S m) (diagonalProduct B m)) := by
  ipra_induct_upto m (trivial) using [subst_rationalEq,subst_diagonalProduct,subst_multiply]
  · have e := (multiply_congr (Γ := Γ) (product_zero diagCellBody S)
      (product_zero diagCellBody B)).eqTrans (multiply_one_left _)
    exact rationalEq_trans (rationalEq_of_eq (product_zero diagCellBody A))
      (rationalEq_symm (rationalEq_trans (rationalEq_of_eq e) (rationalEq_recode _)))
  · ipra_step [ih,hi] using [subst_rationalEq,subst_diagonalProduct,subst_multiply]
    have t := rationalEq_multiply_congr ih (h.allOpen.wk.wk.impE hi)
    refine rationalEq_trans (rationalEq_of_eq (diag_step _ _)) (rationalEq_trans t ?_)
    exact rationalEq_of_eq ((exchange _ _ _ _).eqTrans
      (multiply_congr (diag_step _ _).eqSymm (diag_step _ _).eqSymm))

theorem triangular_relation (a : Γ ⊢[PRAAx] upperTriangular A m)
    (b : Γ ⊢[PRAAx] upperTriangular B m) (h : Γ ⊢[PRAAx] diagonalRelation A S B m) :
    Γ ⊢[PRAAx] rationalEq (determinant A m) (multiply (diagonalProduct S m) (determinant B m)) :=
  rationalEq_trans (upper_triangular_determinant _ _ a) (rationalEq_trans (diagonal_relation h)
    (rationalEq_multiply_congr (rationalEq_refl _) (rationalEq_symm (upper_triangular_determinant _ _ b))))

theorem determinant_factor (nz : Γ ⊢[PRAAx] nonzero (determinant E m))
    (a : Γ ⊢[PRAAx] upperTriangular (matMul C E m m m) m)
    (b : Γ ⊢[PRAAx] upperTriangular (matMul U E m m m) m)
    (h : Γ ⊢[PRAAx] diagonalRelation (matMul C E m m m) S (matMul U E m m m) m) :
    Γ ⊢[PRAAx] rationalEq (determinant C m) (multiply (diagonalProduct S m) (determinant U m)) := by
  have first := divide_of_product nz (determinant_matMul C E m)
  have second := rationalEq_trans (triangular_relation a b h)
    (rationalEq_multiply_congr (rationalEq_refl _) (determinant_matMul U E m))
  exact rationalEq_trans (rationalEq_symm first) (divide_of_product nz (rationalEq_trans second
    (rationalEq_of_eq (multiply_associative _ _ _).eqSymm)))

theorem price_of_factor (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] unimodular p U V m)
    (nz : Γ ⊢[PRAAx] nonzero (diagonalProduct S m))
    (h : Γ ⊢[PRAAx] rationalEq (determinant C m) (multiply (diagonalProduct S m) (determinant U m))) :
    Γ ⊢[PRAAx] nonzero (determinant C m) ⋏
      ZT.eq (value p (determinant C m)) (value p (diagonalProduct S m)) := by
  have e := unimodular_det_unit _ _ _ _ hp hu
  have prod := value_multiply _ _ _ hp nz e.andE₁
  have t := congr_value _ _ _ hp prod.andE₁ h
  refine .andI t.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq t.andE₂,ZT.toZ_eq prod.andE₂,ZT.toZ_add,ZT.toZ_eq e.andE₂]
  simp only [ZT.toZ_ofNat,Q.mk_zero,map_zero,_root_.add_zero]

#print axioms diagonal_relation
#print axioms determinant_factor
#print axioms price_of_factor

end LeanProofs.IPRA.Analysis.RationalLocalFlag
