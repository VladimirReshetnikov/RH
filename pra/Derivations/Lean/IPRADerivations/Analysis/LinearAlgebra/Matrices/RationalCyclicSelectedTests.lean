import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCost
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSelectedImages
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSelectedClearing

/-! # A single ordered block for lifted lengths and local clearing

Select pivots in the target metric G. Measure the tested columns
in a possibly different metric H. It suffices for the tested pool
to agree with a simpler map on the product of differences. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open RationalMatrixAlgebra
open RationalBlockTriangular
open RationalMatrixTraceAndProjectors (matSub subst_matSub matSub_congr_matEq matSub_self
  matAdd_sub_cancel matMul_sub_left matMul_sub_right)
open RationalLocalExceptional (matMul_add_left matMul_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)

open RationalIndependentColumns (select_prefix selectedBlock selectedRank columnCap selected_image_cap)
open RationalSymmetricFactorization (symmetric positivePivots)
open RationalLocalClearing (clearCost cost_integral_right)
open RationalSelectedColumns (selected_clear_cost)
open RationalLocalOptimalCarry (clearCost_congr_matEq)

theorem selected_test (p G H F Y U T L N m f a s : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (sym : Γ ⊢[PRAAx] symmetric G L) (piv : Γ ⊢[PRAAx] positivePivots G L)
    (hsym : Γ ⊢[PRAAx] symmetric H N) (hpiv : Γ ⊢[PRAAx] positivePivots H N)
    (e : Γ ⊢[PRAAx] commuting T m f) (int : Γ ⊢[PRAAx] integralFamily p T m f)
    (iso : Γ ⊢[PRAAx] invariantFamily H U T N m f)
    (cap : Γ ⊢[PRAAx] columnCap H U N m a)
    (eq : Γ ⊢[PRAAx] matEq (matMul U (product T m f) N m m) (matMul F Y N L m) N m)
    (enough : Γ ⊢[PRAAx] le s (selectedRank G Y L m)) :
    let V := selectedBlock G Y L m s
    let W := matMul F V N L s
    Γ ⊢[PRAAx] columnCap H W N s (bound a f) ⋏
      le (clearCost p W N s) (clearCost p U N m) := by
  intro V W
  have sel := (select_prefix G Y L m s sym piv enough).andE₂
  have full := reduced_cap H U T N m f a _ hsym hpiv e iso cap eq
  have cost := cost_integral_right p U _ N m m hp (product_integral p T m f hp int)
  exact .andI (selected_image_cap H F N sel full)
    (le_trans (selected_clear_cost _ _ _ _ _ _ _ _ _ _ hp sel)
      (le_congr (clearCost_congr_matEq p _ _ N m hp eq) (.eqRefl _) cost))

#print axioms selected_test

end LeanProofs.IPRA.Analysis.RationalCyclicAction
