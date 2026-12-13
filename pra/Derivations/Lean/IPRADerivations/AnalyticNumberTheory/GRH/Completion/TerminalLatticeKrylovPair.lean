import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovOrbit

/-! The pairing of the ith row and jth column is a single sample
at time i+j. Keep the total time fixed during the induction. -/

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

def sample (U a b r t : PTm n) := cell (rightMap a (orbit U b r t) one r one) zero zero
def paired (U a b r i j : PTm n) := cell (rightMap (dual U a r i) (orbit U b r j) one r one) zero zero
ipra_subst sample
ipra_subst paired

private theorem move (U a b r i j : PTm n) :
    Γ ⊢[PRAAx] paired U a b r (succ i) j ≐ paired U a b r i (succ j) := by
  unfold paired
  ipra_rw [dual_succ,orbit_succ] using [subst_cell,subst_rightMap]
  exact read (assoc _ _ _ _ _ _ _) (le_refl one) (le_refl one)

private theorem constant (U a b r t i : PTm n) (hi : Γ ⊢[PRAAx] le i t) :
    Γ ⊢[PRAAx] paired U a b r i (monus t i) ≐ sample U a b r t := by
  ipra_induct_upto i (by trivial) using [subst_paired,subst_sample]
  · unfold paired sample
    ipra_rw [dual_zero,monus_zero] using [subst_cell,subst_rightMap,subst_orbit]
  · ipra_step [ih,hk] with [hi] using [subst_paired,subst_sample]
    ipra_rw [Common.monus_succ_of_lt (le_trans hk hi)] at ih using [subst_paired]
    exact (move _ _ _ _ _ _).eqTrans ih

theorem pairing (U a b r i j : PTm n) :
    Γ ⊢[PRAAx] paired U a b r i j ≐ sample U a b r (i+j) := by
  have h := constant (Γ := Γ) U a b r (i+j) i (le_add_right _ _)
  ipra_rw [Common.monus_of_eq (Prf.eqRefl (i+j))] at h using [subst_paired]
  exact h

#print axioms pairing

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
