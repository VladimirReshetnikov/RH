import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeGrouping

/-! For a fixed integral action N in each block, gather the image
columns of the chosen basis. The resulting matrix is integral in
the same basis, independently of the chosen grouping. -/

set_option autoImplicit false
set_option maxHeartbeats 230000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix integralRow subst_integralMatrix)
open RationalGaussianEmbedding (embed_congr)
open RationalMatrixProductDeterminant (product subst_product)
open RationalPrimeValuation (nonzero subst_nonzero)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant subst_determinant)
open TerminalIndexedColumn (equal)
open TerminalIndexedLattice (at_cell)
open TerminalIndexedMatrix (lift subst_lift)
open TerminalLocalCoefficient (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def actionBlock (a : Bool) (X B m u N j : PTm n) :=
  product (coords (pool X B m u) (block a X B m j) m) N m

def collectBody (a : Bool) : PTm 3 :=
  let x := fstT (fstT (var 2))
  let y := sndT (fstT (var 2))
  let m := fstT y
  let u := sndT y
  cell (actionBlock a (fstT x) (sndT x) m u (sndT (var 2)) (pick a m u (var 1)))
    (var 0) (pick (!a) m u (var 1))

def collect (a : Bool) (X B m u N : PTm n) :=
  table (collectBody a) m m (pairT (pairT (pairT X B) (pairT m u)) N)

ipra_subst actionBlock [subst_product,subst_coords,subst_pool,subst_block]
ipra_subst collect

theorem collected (a : Bool) (X B m u N i j : PTm n)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (collect a X B m u N) i j ≐
      cell (actionBlock a X B m u N (pick a m u j)) i (pick (!a) m u j) := by
  refine (table_lookup (collectBody a) m m _ i j hi hj).eqTrans ?_
  have d := fst_pair (Γ := Γ) (pairT (pairT X B) (pairT m u)) N
  have x := d.fstE
  have y := d.sndE
  ipra_congr (cell (actionBlock a (var 0) (var 1) (var 2) (var 3) (var 4) (pick a (var 2) (var 3) (var 6)))
      (var 5) (pick (!a) (var 2) (var 3) (var 6)) : PTm 7)
    with [x.fstE,x.sndE,
      y.fstE,y.sndE,
      snd_pair (pairT (pairT X B) (pairT m u)) N,.eqRefl i,.eqRefl j]
    using [collectBody,subst_actionBlock,subst_pick]

theorem image_column (a : Bool) (X B m u N j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] equal (lift (collect a X B m u N) m)
      (lift (actionBlock a X B m u N (pick a m u j)) m) m j (pick (!a) m u j) := by
  unfold equal
  ipra_enter [hi] with [hj] using [subst_lift,subst_collect,subst_pick,subst_actionBlock]
  ipra_scope i sh Δ shifting [X,B,m,u,N,j]
  have t := pick_lt (!a) m' u' j' (le_trans (Common.one_le_succ j') hj)
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans
    ((embed_congr (collected a X' B' m' u' N' i j' hi hj)).eqTrans
      (matrix_lookup _ _ _ _ _ hi t).eqSymm)

theorem collect_integral (a : Bool) (p X B m N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hn : Γ ⊢[PRAAx] nonzero (determinant B m)) (h : Γ ⊢[PRAAx] integralMatrix p N m) :
    Γ ⊢[PRAAx] integralMatrix p (collect a X B m (index p X B m) N) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,hn,h] using [Fermat.subst_prime,subst_nonzero,
    subst_determinant,subst_integralMatrix,subst_collect,subst_index]
  ipra_scope [i,j] sh Δ shifting [p,X,B,m,N]
  let u := index p' X' B' m'
  have hm := le_trans (Common.one_le_succ j) hj
  have t := block_integral a p' X' B' m' _ hp hn (pick_lt a m' u j hm)
  have c := TerminalIndexedLattice.compose _ _ _ _ hp t h
  exact transfer _ (collected a X' B' m' u N' i j hi hj) (at_cell _ _ _ _ _ c hi (pick_lt (!a) m' u j hm))

#print axioms image_column
#print axioms collect_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSpan
