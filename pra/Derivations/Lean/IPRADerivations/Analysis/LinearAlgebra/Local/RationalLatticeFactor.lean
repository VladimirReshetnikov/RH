import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeAxisColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeMembership
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIntegralBasis

/-! # Integral factorization from column membership

For a full rank integral matrix A, the coordinates of G in its
basis are A⁻¹G. Each column agrees with the integral preimage
supplied by the lattice test. Test integrality at each prime to
assemble these column results into a single matrix factorization. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalCosetCode

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalIndependentColumns (integralColumns integral_of_columns)
open RationalIntegralAdjugate (weight subst_weight)
open RationalIntegralBlocks (integerRect subst_integerRect integral_of_integer
  integer_of_rectTests rectTests)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra
open RationalOrthogonalBasis (subst_colVec)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv ratInv_mul_left ratInv_mul_right)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A G X d r j p : PTm n}

def factorMatrix (A G d r : PTm n) := matMul (ratInv A d) G d d r

def columnsIn (A G d r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶ latticeMem (Syn.shift A) (Syn.shift d)
    (colOfMat (Syn.shift G) (var 0) (Syn.shift d)))

ipra_subst factorMatrix [subst_matMul,subst_ratInv]
ipra_subst columnsIn [subst_latticeMem,subst_colOfMat]

theorem columnsIn_at (h : Γ ⊢[PRAAx] columnsIn A G d r)
    (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] latticeMem A d (colOfMat G j d) := by
  ipra_elim h at j with [hj] using [columnsIn,subst_latticeMem,subst_colOfMat]

private theorem integral_inverse_column (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (nz : Γ ⊢[PRAAx] le one (weight A d))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (h : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] integralRect p (matMul (ratInv A d) X d d one) d one := by
  have w := product_of_code_zero ia nz ix h
  have eq := matEq_trans (matMul_congr_right (ratInv A d) d d one w.andE₂)
    (matMul_inverse_pair_left _ one (ratInv_mul_left A d nz))
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _) eq
    (integral_of_integer hp w.andE₁)

private theorem integral_factor (hp : Γ ⊢[PRAAx] prime p)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (nz : Γ ⊢[PRAAx] le one (weight A d))
    (ig : Γ ⊢[PRAAx] integerRect G d r) (h : Γ ⊢[PRAAx] columnsIn A G d r) :
    Γ ⊢[PRAAx] integralRect p (factorMatrix A G d r) d r := by
  unfold factorMatrix
  apply integral_of_columns hp
  ipra_enter [hj] with [hp,ia,nz,ig,h] using [integralColumns,subst_integralRect,
    subst_matMul,subst_colVec,subst_ratInv,subst_prime,subst_integerRect,subst_weight,subst_columnsIn]
  exact integral_inverse_column hp ia nz (integer_column ig hj) (columnsIn_at h hj)

theorem factor_of_columns (ia : Γ ⊢[PRAAx] integerRect A d d)
    (nz : Γ ⊢[PRAAx] le one (weight A d)) (ig : Γ ⊢[PRAAx] integerRect G d r)
    (h : Γ ⊢[PRAAx] columnsIn A G d r) :
    Γ ⊢[PRAAx] integerRect (factorMatrix A G d r) d r ⋏
      matEq (matMul A (factorMatrix A G d r) d d r) G d r := by
  refine .andI (integer_of_rectTests ?_) (matMul_inverse_pair_left G r (ratInv_mul_right A d nz))
  ipra_enter [_bound,hp] with [ia,nz,ig,h] using [rectTests,subst_prime,subst_integralRect,
    subst_factorMatrix,subst_integerRect,subst_weight,subst_columnsIn]
  exact integral_factor hp ia nz ig h

#print axioms subst_factorMatrix
#print axioms subst_columnsIn
#print axioms columnsIn_at
#print axioms factor_of_columns

end LeanProofs.IPRA.Analysis.RationalCosetCode
