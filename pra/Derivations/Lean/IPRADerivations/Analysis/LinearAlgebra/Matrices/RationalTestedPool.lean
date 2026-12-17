import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityTensorBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTestedBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTestedBudget

/-! # From a tested square basis to a translated pool

The metric is checked on the input space. A local budget on the map
in test coordinates suffices for the same budget on the actual pool.
Only the coordinates of the test need to vary with the prime. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalFullRankSolver

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalIndependentColumns (cap_metric_congr columnCap)
open RationalLocalClearing (localBudget localBudget_test)
open RationalMatrixAlgebra (matEq matMul)
open RationalGreedySubspaceSelection (greedy199Param translateBlockBody)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U : PTm 2}
  {G H H' X V F p R L N m s y a β : PTm n}

theorem tested_pool_inputs (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] tested p H V F s a)
    (e : Γ ⊢[PRAAx] matEq H H' s s)
    (cost : Γ ⊢[PRAAx] localBudget (translateBlockBody U) p R L N m s
      (greedy199Param G zero (matMul X (leftInverse F s s) m s s) m s y) β) :
    Γ ⊢[PRAAx] fullColumns (transpose V s s) s s ⋏ columnCap H' V s s a ⋏
      localBudget (translateBlockBody U) p R L N m s
        (greedy199Param G zero (matMul X V m s s) m s y) β := by
  unfold tested at h
  ipra_rcases h as ⟨rank,test,cap,int⟩
  exact .andI (full_transpose rank)
    (.andI (cap_metric_congr e cap) (localBudget_test hp test int cost))

#print axioms tested_pool_inputs

end LeanProofs.IPRA.Analysis.RationalFullRankSolver
