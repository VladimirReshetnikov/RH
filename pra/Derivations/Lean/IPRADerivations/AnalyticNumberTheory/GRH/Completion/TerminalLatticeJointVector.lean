import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeJointHankel

/-! Run the generator orbit from a vectorized power of the second
operator. Reading the diagonal then gives precisely the mixed trace. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open TerminalLatticeBlocks (vector vector_at subst_vector repeatMatrix subst_repeatMatrix seed
  vector_product repeat_power diagonalRow trace_vector)
open TerminalLatticePolynomial (power subst_power power_zero power_succ power_canonical)
open TerminalLatticeKrylov (orbit subst_orbit orbit_zero orbit_succ sample)
open SpreadCodedMatrixAlgebra (matId canonicalCells subst_canonicalCells rightMap_canonical
  rightMap_id_right rightMap_id_left)
open SpreadNeighborKronecker (inner outer)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem vector_congr {B D s : PTm n} (hs : Γ ⊢[PRAAx] le one s)
    (h : Γ ⊢[PRAAx] same B D s s) :
    Γ ⊢[PRAAx] same (vector B s) (vector D s) (s*s) one := by
  unfold same row
  ipra_enter [hi,hj] with [hs,h] using [subst_vector,subst_same]
  ipra_scope [i,j] sh Δ
  exact (vector_at _ _ _ _ hi hj).eqTrans
    ((read h (inner i hs) (outer hs hi)).eqTrans (vector_at _ _ _ _ hi hj).eqSymm)

theorem second_power (W s j : PTm n) (hs : Γ ⊢[PRAAx] le one s) :
    Γ ⊢[PRAAx] same (rightMap (power (repeatMatrix W s) (s*s) j) (seed s) (s*s) (s*s) one)
      (vector (power W s j) s) (s*s) one :=
  chain (post _ _ (flip (repeat_power _ _ _ hs))) (chain (vector_product _ _ _ hs)
    (vector_congr hs (rightMap_id_right _ _ _ (power_canonical _ _ _))))

theorem first_power (A B b s i : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (hb : Γ ⊢[PRAAx] same b (vector B s) (s*s) one)
    (hc : Γ ⊢[PRAAx] canonicalCells B s s) :
    Γ ⊢[PRAAx] same (orbit (repeatMatrix A s) b (s*s) i)
      (vector (rightMap (power A s i) B s s s) s) (s*s) one := by
  ipra_binduct_upto i using [subst_same,subst_orbit,subst_vector,subst_rightMap,subst_power]
  · ipra_rw [orbit_zero,power_zero] using [subst_same,subst_vector,subst_rightMap]
    exact chain hb (vector_congr hs (flip (rightMap_id_left _ _ _ hc)))
  · ipra_step [ih,_hi] with [hs] using [subst_same,subst_orbit,subst_vector,subst_rightMap,
      subst_power,subst_repeatMatrix]
    ipra_rw [orbit_succ,power_succ] using [subst_same,subst_vector,subst_rightMap]
    exact chain (pre _ _ ih) (chain (vector_product _ _ _ hs) (vector_congr hs (flip (assoc _ _ _ _ _ _ _))))

theorem read_mixed (A W b s i j : PTm n) (hs : Γ ⊢[PRAAx] le one s)
    (hb : Γ ⊢[PRAAx] same b (vector (power W s j) s) (s*s) one) :
    Γ ⊢[PRAAx] sample (repeatMatrix A s) (diagonalRow s) b (s*s) i ≐ mixed A W s i j :=
  (read (pre _ _ (first_power _ _ _ _ _ hs hb (power_canonical _ _ _))) (le_refl one) (le_refl one)).eqTrans
    (trace_vector _ _ (rightMap_canonical _ _ _ _ _))

#print axioms vector_congr
#print axioms second_power
#print axioms first_power
#print axioms read_mixed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeJoint
