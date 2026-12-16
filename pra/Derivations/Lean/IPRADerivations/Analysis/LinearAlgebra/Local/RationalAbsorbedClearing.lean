import IPRADerivations.Core.LogicTactics
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingSum
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearingProduct

/-! # Local cost of extending a basis from a pool of columns

The old prefix is unchanged. Clearing the image of the entire pool
also clears every new column, independently of the pivot decisions. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra
open RationalBlockMatrices (subMat)
open RationalLocalOptimalCarry (clearCost_congr_matEq)
open RationalLocalDefect (matEq_hcat_subMat)
open RationalSelectedColumns (selected_clear_cost)
open RationalDeterminantPrimeIntegral (subst_integral)
open GaussianPolynomialDeterminantTerms (subst_cell)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalSymmetricFactorization (symmetric positivePivots subst_symmetric subst_positivePivots)
open RationalOrthogonalBasis (absorbBasis absorbRank absorbCols_kernel_complement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cost_empty (p A m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] clearCost p A m zero ≐ zero := by
  apply cost_integral _ _ _ _ hp
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] using [subst_integral,subst_cell]
  exact lt_irrefl _ _ (lt_of_lt_of_le hj (zero_le _))

theorem cost_split (p T B V L m u c : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (pre : Γ ⊢[PRAAx] matEq (subMat B zero zero m u) V m u) :
    Γ ⊢[PRAAx] le (clearCost p (matMul T B L m (u+c)) L (u+c))
      (clearCost p (matMul T V L m u) L u +
        clearCost p (matMul T (subMat B zero u m c) L m c) L c) :=
  le_congr (clearCost_congr_matEq p _ _ L (u+c) hp
      (matMul_congr_right T L m (u+c) (matEq_hcat_subMat B m u c))).eqSymm
    (congrAdd (clearCost_congr_matEq p _ _ L u hp (matMul_congr_right T L m u pre)) (.eqRefl _))
    (image_clearCost_hcat p T _ _ L m u c hp)

theorem absorbed_cost (p T G V W L m u k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric G m) (piv : Γ ⊢[PRAAx] positivePivots G m)
    (pos : Γ ⊢[PRAAx] positivePivots (metricGram G V m u) u) :
    let B := absorbBasis G V W m u k
    let r := absorbRank G V W m u k
    Γ ⊢[PRAAx] le (clearCost p (matMul T B L m r) L r)
      (clearCost p (matMul T V L m u) L u + clearCost p (matMul T W L m k) L k) := by
  intro B r
  have h := absorbCols_kernel_complement G V W m u k sym piv pos
  dsimp only at h
  ipra_rcases h as ⟨_,_,size,pre,_,_,_,_,_,_,_,pick⟩
  ipra_rw [size] using [subst_clearCost,subst_matMul]
  exact le_trans (cost_split p T B V L m u _ hp pre)
    (add_le_add_left _ (selected_clear_cost p T B W L m u _ _ k hp pick))

end LeanProofs.IPRA.Analysis.RationalLocalClearing
