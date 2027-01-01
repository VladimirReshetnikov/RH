import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixScaleBound
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixSum
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTableExt

/-! # Congruence of rectangular Gaussian matrix sums

Only the summands on the finite range matter. In particular, one can
cap the weights outside that range without changing the matrix code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedMatrixAlgebra (subst_matScale)
open GaussianRationalFiniteSum (termsEqual subst_termsEqual term_equal_at)
open RationalMatrixAlgebra (cell_congr)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem matrixSum_congr (F G : PTm 2) (N x y m k : PTm n)
    (h : Γ ⊢[PRAAx] termsEqual F G N x y) :
    Γ ⊢[PRAAx] matrixSum F N x m k ≐ matrixSum G N y m k := by
  ipra_table_ext [hi,hj] with [h] using [subst_matrixSum,subst_termsEqual]
  ipra_scope [i,j] sh Δ shifting [N,x,y]
  refine (matrixSum_at F N' x' hi hj).eqTrans
    ((GaussianRationalFiniteSum.sum_congr_bounded _ _ _ _ _ ?_).eqTrans (matrixSum_at G N' y' hi hj).eqSymm)
  unfold termsEqual
  ipra_enter [ht] with [h] using [subst_termsEqual,subst_inst2]
  ipra_scope t _ _ shifting [x',y',i,j]
  exact ipra_chain [matSumCellBody_at F t x'' i' j',
    cell_congr (term_equal_at F G _ _ _ t h ht) (.eqRefl _) (.eqRefl _),
    ← matSumCellBody_at G t y'' i' j']

theorem scaledBody_congr (F G H : PTm 2) (N z w y m k : PTm n)
    (h : Γ ⊢[PRAAx] termsEqual G H N z w) :
    Γ ⊢[PRAAx] matrixSum (scaledBody F G) N (pairT (pairT z y) (pairT m k)) m k ≐
      matrixSum (scaledBody F H) N (pairT (pairT w y) (pairT m k)) m k := by
  apply matrixSum_congr
  unfold termsEqual
  ipra_enter [hi] with [h] using [subst_termsEqual,subst_inst2]
  ipra_scope i _ _ shifting [z,w,y,m,k]
  ipra_rw [scaledBody_at F G i z' y' m' k', term_equal_at G H _ _ _ i h hi]
    using [subst_matScale]
  exact (scaledBody_at F H i w' y' m' k').eqSymm

#print axioms matrixSum_congr
#print axioms scaledBody_congr

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
