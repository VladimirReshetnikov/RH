import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartResidual

/-! Eliminate the normalized error table. Its exact entries are
obtained by signed rational division and its integrality follows
from the valuations of the nonzero sampled differences. -/

set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 6700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPolynomialMonicNorm (input subst_input)
open GaussianRationalHorner (qmul subst_qmul)
open Primes (prime)
open RationalAlgebra (multiply_congr)
open RationalArithmetic (add_guard)
open RationalDeterminantPrimeIntegral (integralMatrix)
open RationalGaussianEmbedding (embed embed_congr embed_multiply subst_embed)
open RationalMatrixProductDeterminant (product)
open RationalPrimeValuation (nonzero subst_nonzero)
open TerminalIndexedCompanion (unit)
open TerminalIndexedLattice (walk)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem computed_at (A C m i j : PTm n) (hd : Γ ⊢[PRAAx] nonzero (cost C m))
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] embed (residual A C i j) ≐ qmul (embed (cost C m)) (embed (cell (divided A C m) i j)) :=
  (embed_congr ((multiply_congr (.eqRefl _) (divided_at _ _ _ _ _ hi hj)).eqTrans
    (cancel (residual A C i j) (cost C m) hd (add_guard _ _))).eqSymm).eqTrans (embed_multiply _ _)

theorem computed_precision (F H c T m : PTm n) (h : Γ ⊢[PRAAx] input F H m zero zero)
    (hd : Γ ⊢[PRAAx] nonzero (cost (vandermonde T m) m)) :
    Γ ⊢[PRAAx] precision F H c T (divided (image F H c T m) (vandermonde T m) m) m := by
  unfold precision precisionRow
  ipra_enter [hi,hj] with [h,hd] using [subst_input,subst_nonzero,subst_cost,subst_vandermonde,
    subst_defect,subst_image,subst_divided,subst_cell,subst_qmul,subst_embed]
  ipra_scope [i,j] sh Δ shifting [F,H,c,T,m]
  exact (residual_at F' H' c' T' m' i j h hi hj).eqSymm.eqTrans (computed_at _ _ _ _ _ hd hi hj)

theorem split_of_tests (p F H c T m i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] input F H m zero zero) (ht : Γ ⊢[PRAAx] good p T m)
    (z : Γ ⊢[PRAAx] firstIntegral p (image F H c T m) m)
    (hn : Γ ⊢[PRAAx] nonzero (cost (vandermonde T m) m))
    (t : Γ ⊢[PRAAx] tests p (image F H c T m) (vandermonde T m) m) :
    Γ ⊢[PRAAx] integralMatrix p (product (vandermonde T m) (walk (action F H c m) (unit m) m i) m) m :=
  split_of_precision _ _ _ _ _ _ _ i hp h ht z hn (integral_divided _ _ _ _ hp hn t)
    (computed_precision _ _ _ _ _ h hn)

#print axioms computed_precision
#print axioms split_of_tests

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
