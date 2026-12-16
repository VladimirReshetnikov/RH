import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGramPrefix
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedColumns

/-! # Selecting independent columns under a uniform squared length cap

Start the orthogonal projection algorithm with no columns. Keep any
requested prefix of the accepted columns. The same index witnesses
transfer both metric bounds and integrality under linear maps. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7800

namespace LeanProofs.IPRA.Analysis.RationalIndependentColumns

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalMatrixAlgebra
open RationalBlockMatrices (subMat subst_subMat)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalOrthogonalBasis (absorbRank absorbBasis absorbIdx absorbIdxMatch subst_absorbIdxMatch
  absorbCols_kernel_complement positivePivots_zero colVec subst_colVec rationalLE_of_rationalEq_left)
open RationalPositiveDefiniteInverse (quadForm subst_quadForm)
open RationalArgmin (rationalLE subst_rationalLE)
open RationalSelectedColumns (selected_at integral_selected_columns)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open private colVec_eq_subMat_colVec quadForm_congr_vec from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalOrthogonalBasis

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnCap (G V m u a : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift u) ⟶
    rationalLE (quadForm (Syn.shift G) (colVec (Syn.shift V) (Syn.shift m) (var 0)) (Syn.shift m))
      (Syn.shift a))

ipra_subst columnCap [subst_rationalLE,subst_quadForm,subst_colVec,Syn.subst_shift,Syn.shift_subst]

theorem column_cap_at {G V m u a j : PTm n} (cap : Γ ⊢[PRAAx] columnCap G V m u a)
    (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] rationalLE (quadForm G (colVec V m j) m) a := by
  ipra_elim cap at j with [hj] using [columnCap,subst_rationalLE,subst_colVec,subst_quadForm]

def selectedRank (G W m k : PTm n) := absorbRank G zero W m zero k

def selectedBlock (G W m k u : PTm n) :=
  subMat (absorbBasis G zero W m zero k) zero zero m u

theorem select_prefix (G W m k u : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m)
    (enough : Γ ⊢[PRAAx] le u (selectedRank G W m k)) :
    let V := selectedBlock G W m k u
    Γ ⊢[PRAAx] positivePivots (metricGram G V m u) u ⋏
      absorbIdxMatch (absorbBasis G zero W m zero k) W m zero (absorbIdx G zero W m zero k) u k := by
  intro V
  have data := absorbCols_kernel_complement G zero W m zero k sym piv (positivePivots_zero _)
  have len := data.andE₂.andE₂.andE₁
  have size := le_congr (.eqRefl u) (len.eqTrans (zero_add _)) enough
  have pick := data.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  refine .andI (RationalGramPrefix.positive_prefix _ _ _ _ _ enough data.andE₁) ?_
  unfold absorbIdxMatch
  ipra_enter [hj] with [size,pick] using [subst_absorbIdxMatch,subst_cell,subst_matEq,subst_colVec]
  exact selected_at pick (le_trans hj size)

theorem selected_cap (G B W m u idx k a : PTm n)
    (sel : Γ ⊢[PRAAx] absorbIdxMatch B W m zero idx u k)
    (cap : Γ ⊢[PRAAx] columnCap G W m k a) :
    Γ ⊢[PRAAx] columnCap G (subMat B zero zero m u) m u a := by
  unfold columnCap
  ipra_enter [hj] with [sel,cap] using [subst_absorbIdxMatch,subst_columnCap,subst_subMat,
    subst_rationalLE,subst_colVec,subst_quadForm]
  ipra_scope j sh Δ shifting [B,m,u]
  have pick := selected_at sel hj
  have hi := pick.andE₁
  have chosen := pick.andE₂
  ipra_rw [zero_add j] at chosen using [subst_matEq,subst_colVec]
  have same := colVec_eq_subMat_colVec (B := B') (matEq_refl _ m' u') hj
  refine rationalLE_of_rationalEq_left (quadForm_congr_vec
    (matEq_trans (matEq_symm chosen) same)) ?_
  exact column_cap_at cap hi

theorem independent_short_columns (G W m k u a : PTm n)
    (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m)
    (enough : Γ ⊢[PRAAx] le u (selectedRank G W m k))
    (cap : Γ ⊢[PRAAx] columnCap G W m k a) :
    let V := selectedBlock G W m k u
    Γ ⊢[PRAAx] positivePivots (metricGram G V m u) u ⋏ columnCap G V m u a := by
  intro V
  have h := select_prefix _ _ _ _ _ sym piv enough
  exact .andI h.andE₁ (selected_cap _ _ _ _ _ _ _ _ h.andE₂ cap)

theorem independent_integral_columns (p A L G W m k u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric G m)
    (piv : Γ ⊢[PRAAx] positivePivots G m)
    (enough : Γ ⊢[PRAAx] le u (selectedRank G W m k))
    (int : Γ ⊢[PRAAx] integralRect p (matMul A W L m k) L k) :
    Γ ⊢[PRAAx] integralRect p (matMul A (selectedBlock G W m k u) L m u) L u :=
  integral_selected_columns _ _ _ _ _ _ _ _ _ _ hp (select_prefix _ _ _ _ _ sym piv enough).andE₂ int

#print axioms independent_short_columns
#print axioms independent_integral_columns

end LeanProofs.IPRA.Analysis.RationalIndependentColumns
