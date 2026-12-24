import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalColumnHeightLaws
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStarAlgebraTraceForm
import IPRADerivations.Core.SearchParameters

/-! # Selecting a nonzero column of a rectangular matrix

Search for the first column with positive height. The height test
detects a zero column even for entries with arbitrary denominators. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalEigenColumn

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalArgmin (subst_rationalEq)
open RationalBlockTriangular (zeroMat subst_zeroMat zeroMat_at)
open RationalColumnHeight (height subst_height height_zero zero_of_height_zero)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalMatrixAlgebra (matEq matEqRow)
open RationalOrthogonalBasis (vecZero)
open RationalPositiveDefiniteEquivalence (vecZero_at)
open RationalStarAlgebraTraceForm (colOfMat subst_colOfMat colOfMat_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {W d k j : PTm n}

private def zeroTest : PTm 3 :=
  eqb (height (colOfMat (var 1) (var 0) (var 2)) (var 2)) zero

def liveIndex (W d k : PTm n) := Search.Finite.mu zeroTest k ![W,d]

def eigenColumn (W d k : PTm n) := colOfMat W (liveIndex W d k) d

ipra_subst liveIndex [Search.Finite.subst_mu]
ipra_subst eigenColumn [subst_colOfMat,subst_liveIndex]

private theorem zeroTest_at (W d j : PTm n) :
    Search.Finite.applyBody zeroTest j ![W,d] = eqb (height (colOfMat W j d) d) zero := by
  simp only [Search.Finite.applyBody,zeroTest,subst_eqb,subst_height,subst_colOfMat,
    PTm.subst_zero,Syn.subst_var]
  rfl

theorem zero_before (hj : Γ ⊢[PRAAx] lt j (liveIndex W d k)) :
    Γ ⊢[PRAAx] vecZero (colOfMat W j d) d := by
  have h := (Search.Finite.search_spec zeroTest k j ![W,d]).andE₂.andE₂.impE hj
  rw [zeroTest_at] at h
  exact zero_of_height_zero (Common.eq_of_eqb_ne h)

theorem zero_of_no_live (h : Γ ⊢[PRAAx] le k (liveIndex W d k)) :
    Γ ⊢[PRAAx] matEq W (zeroMat d k) d k := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h] using [subst_liveIndex,subst_le,subst_rationalEq,
    subst_cell,subst_zeroMat]
  ipra_scope [i,j] _ _ shifting [W,d,k]
  exact ipra_chain rationalEq_trans [
    rationalEq_of_eq (colOfMat_at W' j d' i hi).eqSymm,
    vecZero_at (zero_before (le_trans hj h)) hi,
    rationalEq_of_eq (zeroMat_at d' k' i j hi hj).eqSymm]

theorem liveIndex_spec (nz : Γ ⊢[PRAAx] neg (matEq W (zeroMat d k) d k)) :
    Γ ⊢[PRAAx] lt (liveIndex W d k) k ⋏ neg (vecZero (eigenColumn W d k) d) := by
  let j := liveIndex W d k
  have s := Search.Finite.search_spec (Γ := Γ) zeroTest k zero ![W,d]
  refine .orE (lt_or_le j k) (.andI Prf.hyp0 ?_)
    (.botE _ (nz.wk.impE (zero_of_no_live Prf.hyp0)))
  have hit := s.andE₂.andE₁.wk.impE (Prf.hyp0 (φ := lt j k))
  rw [zeroTest_at] at hit
  exact .impI ((Common.ne_of_eqb_zero hit).wk.impE (height_zero Prf.hyp0))

#print axioms subst_liveIndex
#print axioms subst_eigenColumn
#print axioms zero_before
#print axioms zero_of_no_live
#print axioms liveIndex_spec

end LeanProofs.IPRA.Analysis.RationalEigenColumn
