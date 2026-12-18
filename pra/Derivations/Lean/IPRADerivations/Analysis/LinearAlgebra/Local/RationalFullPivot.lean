import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOptimalScale
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSquareTest

/-! # Minimum local cost of a prefix of independent columns

Any nonempty prefix has a nonzero entry. A zero pivot would force
the entire prefix to vanish, including its image under a left inverse. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at matMul_zero_right)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalFullRankSolver (leftInverse fullColumns left_inverse)
open RationalGaussianEmbedding (scalarOne scalarZero subst_scalarZero)
open RationalLocalInversion (scaleMat)
open RationalLocalLattice (width_le)
open RationalLocalSmith (nonzero_or_rationalEq_zero)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero value)
open RationalPrimeValuationOrder (minValScan_bound minValPivot_at value_one not_nonzero_of_rationalEq_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p b A m r k : PTm n}

theorem zero_of_zero_pivot (h : Γ ⊢[PRAAx] rationalEq (pivotEntry p A m k) scalarZero) :
    Γ ⊢[PRAAx] matEq A (zeroMat m k) m k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_rationalEq,subst_pivotEntry,subst_zeroMat,
    subst_scalarZero,subst_cell]
  ipra_scope [i,j] sh Δ shifting [p,A,m,k]
  refine rationalEq_trans ?_ (rationalEq_of_eq (zeroMat_at m' k' i j hi hj).eqSymm)
  ipra_cases (nonzero_or_rationalEq_zero (cell A' i j)) as [nz,z] with [h,hi,hj]
  · exact not_nonzero_of_rationalEq_zero h
      (minValPivot_at A' p' m' k' i j i j hi hj nz hi hj).andE₂.andE₂.andE₁
  · exact z

theorem prefix_pivot (hk : Γ ⊢[PRAAx] le one k) (hr : Γ ⊢[PRAAx] le k r)
    (h : Γ ⊢[PRAAx] fullColumns A m r) (p : PTm n) :
    Γ ⊢[PRAAx] nonzero (pivotEntry p A m k) := by
  ipra_cases (nonzero_or_rationalEq_zero (pivotEntry p A m k)) as [nz,z] with [hk,hr,h]
  · exact nz
  let J := leftInverse A m r
  have hr' : _ ⊢[PRAAx] lt zero r := le_trans hk hr
  have a := matEq_trans (matMul_congr_right J r m k (zero_of_zero_pivot z))
    (matMul_zero_right r m k J)
  have e := (matMul_cell J A r m r zero zero hr' hr').eqTrans
    (matMul_cell J A r m k zero zero hr' hk).eqSymm
  have id := matEq_at (left_inverse A m r h) hr' hr'
  have impossible := rationalEq_trans (rationalEq_of_eq (identityMat_diag r zero zero hr' hr'
    (.eqRefl _)).eqSymm) (rationalEq_trans (rationalEq_symm id)
    (rationalEq_trans (rationalEq_of_eq e) (rationalEq_trans (matEq_at a hr' hk)
      (rationalEq_of_eq (zeroMat_at r k zero zero hr' hk)))))
  exact not_nonzero_of_rationalEq_zero impossible
    (value_one two LeanProofs.IPRA.AnalyticNumberTheory.PhiLower.prime_two).andE₁

theorem prefix_minimal (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k) (hr : Γ ⊢[PRAAx] le k r)
    (h : Γ ⊢[PRAAx] fullColumns A m r) (hb : Γ ⊢[PRAAx] nonzero b)
    (src : Γ ⊢[PRAAx] integralRect p (scaleMat b A m k) m k) :
    Γ ⊢[PRAAx] zle (value p (optimalScale p A m k)) (value p b) := by
  have hm := le_trans hk (le_trans hr (width_le h))
  refine optimalScale_minimal hp ?_ ?_ (prefix_pivot hk hr h p) hb src
  · exact minValScan_bound _ _ _ _ hm
  · exact minValScan_bound _ _ _ _ hk

#print axioms zero_of_zero_pivot
#print axioms prefix_pivot
#print axioms prefix_minimal

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
