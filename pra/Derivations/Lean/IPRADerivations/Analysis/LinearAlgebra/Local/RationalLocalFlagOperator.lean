import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalFlagTriangular

/-! # Simultaneous clearing with a common rational flag

Let Gᵢ be triangular in E, with i-th diagonal entry sᵢ. Choose a
locally unimodular U making U E upper triangular and take row i of
U Gᵢ. The resulting C has C E upper triangular too. Its i-th
diagonal entry is sᵢ (U E)ᵢᵢ, so det C = (∏ sᵢ) det U.
Common eigenvectors also suffice, without coding triangular matrices. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (multiply_rationalEq_congr multiply_zero_right
  rationalEq_of_eq rationalEq_refl rationalEq_trans rationalEq_symm)
open RationalGaussianEmbedding (subst_scalarZero)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value)
open RationalProductValues (regular value_product total)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTriangularDeterminant (upperTriangular upperTriangularRow subst_upperTriangular
  diagCellBody diagonalProduct nonzeroDiagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p E U G T m d i j S P : PTm n}

def flagActs (G E T S m : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    let k := var 0
    let r := Syn.shift m
    let B := entry (Syn.shift T) k
    matEq (matMul (entry (Syn.shift G) k) (Syn.shift E) r r r)
      (matMul (Syn.shift E) B r r r) r r ⋏ upperTriangular B r ⋏
      rationalEq (cell B k k) (cell (Syn.shift S) k k))

ipra_subst flagActs [subst_matEq,subst_matMul,subst_entry,subst_upperTriangular,
  subst_rationalEq,subst_cell,Syn.subst_shift,Syn.shift_subst]

theorem flagActs_at (h : Γ ⊢[PRAAx] flagActs G E T S m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] matEq (matMul (entry G i) E m m m) (matMul E (entry T i) m m m) m m ⋏
      upperTriangular (entry T i) m ⋏ rationalEq (cell (entry T i) i i) (cell S i i) := by
  ipra_elim h at i with [hi] using [flagActs,subst_matEq,subst_matMul,subst_entry,
    subst_upperTriangular,subst_rationalEq,subst_cell]

theorem flag_cell (base : Γ ⊢[PRAAx] upperTriangular (matMul U E m m m) m)
    (h : Γ ⊢[PRAAx] flagActs G E T S m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] le j i) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (combine U G m) E m m m) i j)
      (multiply (cell (matMul U E m m m) i i) (cell (entry T i) i j)) := by
  have a := flagActs_at h hi
  have eq := matEq_trans (matMul_assoc U (entry G i) E m m m m)
    (matEq_trans (matMul_congr_right U _ _ _ a.andE₁)
      (matEq_symm (matMul_assoc U E (entry T i) m m m m)))
  have lt := lt_of_le_of_lt hj hi
  exact rationalEq_trans (rationalEq_of_eq (combine_apply U G E hi lt))
    (rationalEq_trans (matEq_at eq hi lt) (lower_product base a.andE₂.andE₁ hi hj))

def compatible (G E U S m : PTm n) :=
  upperTriangular (matMul (combine U G m) E m m m) m ⋏
    diagonalRelation (matMul (combine U G m) E m m m) S (matMul U E m m m) m

theorem flag_compatible (base : Γ ⊢[PRAAx] upperTriangular (matMul U E m m m) m)
    (h : Γ ⊢[PRAAx] flagActs G E T S m) :
    Γ ⊢[PRAAx] compatible G E U S m := by
  unfold compatible
  refine .andI ?_ ?_
  · unfold upperTriangular upperTriangularRow
    ipra_enter [hi,hj,hji] with [base,h] using [subst_upperTriangular,subst_flagActs,
      subst_matMul,subst_cell,subst_combine,subst_rationalEq,subst_scalarZero]
    have z := reduced_at (flagActs_at h hi).andE₂.andE₁ hi hj hji
    exact rationalEq_trans (flag_cell base h hi (le_of_lt hji)) (rationalEq_of_eq
      ((multiply_rationalEq_congr (rationalEq_refl _) z).eqTrans (multiply_zero_right _)))
  unfold diagonalRelation
  ipra_enter [hi] with [base,h] using [subst_upperTriangular,subst_flagActs,
    subst_matMul,subst_cell,subst_combine,subst_rationalEq,subst_multiply]
  exact rationalEq_trans (flag_cell base h hi (le_refl _)) (rationalEq_of_eq
    ((multiply_rationalEq_congr (rationalEq_refl _)
      (flagActs_at h hi).andE₂.andE₂).eqTrans (multiply_commutative _ _)))

theorem eigen_compatible (base : Γ ⊢[PRAAx] upperTriangular (matMul U E m m m) m)
    (h : Γ ⊢[PRAAx] eigenRows G E S m) :
    Γ ⊢[PRAAx] compatible G E U S m := by
  unfold compatible
  refine .andI ?_ ?_
  · unfold upperTriangular upperTriangularRow
    ipra_enter [hi,hj,hji] with [base,h] using [subst_upperTriangular,subst_eigenRows,
      subst_matMul,subst_cell,subst_combine,subst_rationalEq,subst_scalarZero]
    exact rationalEq_trans (eigen_cell _ h hi hj) (rationalEq_of_eq
      ((multiply_rationalEq_congr (rationalEq_refl _)
        (reduced_at base hi hj hji)).eqTrans (multiply_zero_right _)))
  unfold diagonalRelation
  ipra_enter [hi] with [h] using [subst_eigenRows,subst_matMul,subst_cell,
    subst_combine,subst_rationalEq,subst_multiply]
  exact eigen_cell _ h hi hi

def assemble (p E G m : PTm n) := combine (basis p E m) G m

ipra_subst assemble [subst_combine,subst_basis]

theorem assemble_integral (E : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralOperators p G m) :
    Γ ⊢[PRAAx] integralRect p (assemble p E G m) m m :=
  combine_integral hp (adapted E m hp).andE₁.andE₁ h

theorem assemble_clears (E : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] commonImage p G P m d) :
    Γ ⊢[PRAAx] integralRect p (matMul (assemble p E G m) P m m d) m d :=
  combine_clears hp (adapted E m hp).andE₁.andE₁ h

theorem assemble_factor (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant E m))
    (h : Γ ⊢[PRAAx] eigenRows G E S m ⋎ flagActs G E T S m) :
    Γ ⊢[PRAAx] rationalEq (determinant (assemble p E G m) m)
      (multiply (diagonalProduct S m) (determinant (basis p E m) m)) := by
  have base := (adapted E m hp).andE₂
  have a : Γ ⊢[PRAAx] compatible G E (basis p E m) S m := by
    ipra_cases h as [e,f] with [base]
    · exact eigen_compatible base e
    · exact flag_compatible base f
  exact determinant_factor nz a.andE₁ base a.andE₂

theorem assemble_value (hp : Γ ⊢[PRAAx] prime p)
    (nz : Γ ⊢[PRAAx] nonzero (determinant E m))
    (h : Γ ⊢[PRAAx] eigenRows G E S m ⋎ flagActs G E T S m)
    (reg : Γ ⊢[PRAAx] nonzeroDiagonal S m) :
    Γ ⊢[PRAAx] nonzero (determinant (assemble p E G m) m) ⋏
      ZT.eq (value p (determinant (assemble p E G m) m)) (total diagCellBody p m S) := by
  have r : Γ ⊢[PRAAx] regular diagCellBody m S := by
    simpa only [nonzeroDiagonal,regular,diagCellBody,inst2,subst_cell,Syn.subst_var,Matrix.cons_val_zero,
      Matrix.cons_val_one] using reg
  have v := value_product hp r
  have t := price_of_factor hp (adapted E m hp).andE₁ v.andE₁ (assemble_factor hp nz h)
  exact .andI t.andE₁ (ZT.derive ((ZT.toZ_eq t.andE₂).trans (ZT.toZ_eq v.andE₂)))

#print axioms assemble_integral
#print axioms assemble_clears
#print axioms assemble_factor
#print axioms assemble_value

end LeanProofs.IPRA.Analysis.RationalLocalFlag
