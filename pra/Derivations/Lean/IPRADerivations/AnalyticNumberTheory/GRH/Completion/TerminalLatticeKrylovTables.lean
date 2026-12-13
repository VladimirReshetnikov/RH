import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovPair

/-! Construct the two integral rectangular matrices from the input
operator and the initial row and column. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def columnBody : PTm 3 :=
  cell (orbit (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 1)) (var 0) zero

private def rowBody : PTm 3 :=
  cell (dual (fstT (var 2)) (fstT (sndT (var 2))) (sndT (sndT (var 2))) (var 0)) zero (var 1)

def columns (U b r m : PTm n) := table columnBody r m (pairT U (pairT b r))
def rows (U a r m : PTm n) := table rowBody m r (pairT U (pairT a r))
ipra_subst columns
ipra_subst rows

theorem column_at (U b r m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (columns U b r m) i j ≐ cell (orbit U b r j) i zero := by
  refine (table_lookup columnBody r m _ i j hi hj).eqTrans ?_
  ipra_eval [columnBody,subst_orbit]

theorem row_at (U a r m i j : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] cell (rows U a r m) i j ≐ cell (dual U a r i) zero j := by
  refine (table_lookup rowBody m r _ i j hi hj).eqTrans ?_
  ipra_eval [rowBody,subst_dual]

theorem columns_integral (p U b r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] matIntegral p U r r) (hb : Γ ⊢[PRAAx] matIntegral p b r one) :
    Γ ⊢[PRAAx] matIntegral p (columns U b r m) r m := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,hu,hb] using [Fermat.subst_prime,subst_matIntegral,subst_columns]
  exact qDivisible_congr _ _ (column_at _ _ _ _ _ _ hi hj).eqSymm
    (matDivisible_at (orbit_integral _ _ _ _ _ hp hu hb) hi (le_refl one))

theorem rows_integral (p U a r m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] matIntegral p U r r) (ha : Γ ⊢[PRAAx] matIntegral p a one r) :
    Γ ⊢[PRAAx] matIntegral p (rows U a r m) m r := by
  unfold matIntegral matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,hu,ha] using [Fermat.subst_prime,subst_matIntegral,subst_rows]
  exact qDivisible_congr _ _ (row_at _ _ _ _ _ _ hi hj).eqSymm
    (matDivisible_at (dual_integral _ _ _ _ _ hp hu ha) (le_refl one) hj)

#print axioms column_at
#print axioms row_at
#print axioms columns_integral
#print axioms rows_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
