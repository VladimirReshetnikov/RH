import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexStackQuotient

/-! Collect the first column of each power times a starting matrix.
The resulting coordinate table stays integral at p regardless of the
size of the power basis in the ambient field. -/

set_option autoImplicit false
set_option maxHeartbeats 215000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open Primes (prime)
open RationalDeterminantPrimeIntegral (integralMatrix integralRow subst_integralMatrix)
open RationalGaussianEmbedding (embed_congr)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalIndexedColumn (equal)
open TerminalIndexedLattice (walk integral_walk at_cell)
open TerminalIndexedMatrix (lift)
open TerminalLocalCoefficient (transfer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 3 :=
  let x := var 2
  cell (walk (fstT x) (fstT (sndT x)) (sndT (sndT x)) (var 1)) (var 0) zero

def collect (H U m : PTm n) := table body m m (pairT H (pairT U m))

ipra_subst collect

theorem read (H U m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (collect H U m) i j ≐ cell (walk H U m j) i zero := by
  refine (table_lookup body m m _ i j hi hj).eqTrans ?_
  ipra_eval [body]

theorem column (H U m j : PTm n) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] equal (lift (collect H U m) m) (lift (walk H U m j) m) m j zero := by
  unfold equal
  ipra_enter [hi] with [hj]
  have hm := le_trans (Common.one_le_succ _) hi
  exact (matrix_lookup _ _ _ _ _ hi hj).eqTrans ((embed_congr (read _ _ _ _ _ hi hj)).eqTrans
    (matrix_lookup _ _ _ _ _ hi hm).eqSymm)

theorem integral (p H U m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] integralMatrix p H m) (u : Γ ⊢[PRAAx] integralMatrix p U m) :
    Γ ⊢[PRAAx] integralMatrix p (collect H U m) m := by
  unfold integralMatrix integralRow
  ipra_enter [hi,hj] with [hp,h,u] using [Fermat.subst_prime,subst_integralMatrix,subst_collect]
  ipra_scope [i,j] sh Δ
  exact transfer _ (read _ _ _ i j hi hj)
    (at_cell _ _ _ _ _ (integral_walk _ _ _ _ j hp h u) hi (le_trans (Common.one_le_succ j) hj))

#print axioms column
#print axioms integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexOrbit
