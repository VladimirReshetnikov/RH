import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeKrylovColumns

/-! Matrix powers on the local space. Using the identity on both
sides of the action handles raw Gaussian codes at exponent zero. -/

set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open Primes (prime)
open SpreadCodedPAdicIntegrality (matIntegral matDivisible matDivisibleRow matDivisible_at
  matIntegral_rightMap subst_matIntegral subst_matDivisible qDivisible qDivisible_congr)
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra (matId subst_matId rightMap_id_right_at rightMap_id_left_at same_refl)
open TerminalLatticeKrylov (orbit orbit_zero orbit_succ subst_orbit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def start : PTm 1 := matId (sndT (var 0))
private def step : PTm 3 :=
  rightMap (fstT (var 2)) (var 1) (sndT (var 2)) (sndT (var 2)) (sndT (var 2))

def power (U r j : PTm n) := ap2 (rec2 start step) j (pairT U r)
ipra_subst power

theorem power_zero (U r : PTm n) : Γ ⊢[PRAAx] power U r zero ≐ matId r := by
  refine (rec2_zero start step (pairT U r)).eqTrans ?_
  ipra_eval [start,subst_matId]

theorem power_succ (U r j : PTm n) :
    Γ ⊢[PRAAx] power U r (succ j) ≐ rightMap U (power U r j) r r r := by
  refine (rec2_succ start step j (pairT U r)).eqTrans ?_
  ipra_eval [step,power,subst_rightMap]

def central (U Z r : PTm n) := same (rightMap U Z r r r) (rightMap Z U r r r) r r
ipra_subst central

theorem unit_central (U r : PTm n) : Γ ⊢[PRAAx] central U (matId r) r := by
  unfold central same row
  ipra_enter [hi,hj] using [subst_rightMap,subst_matId]
  exact (rightMap_id_right_at _ _ _ _ _ hi hj).eqTrans (rightMap_id_left_at _ _ _ _ _ hi hj).eqSymm

theorem power_central (U r j : PTm n) : Γ ⊢[PRAAx] central U (power U r j) r := by
  ipra_binduct_upto j using [subst_central,subst_power]
  · ipra_rw [power_zero] using [subst_central]
    exact unit_central _ _
  · ipra_step [ih,_hi] using [subst_central,subst_power]
    ipra_rw [power_succ] using [subst_central]
    exact chain (pre _ _ ih) (flip (assoc _ _ _ _ _ _ _))

theorem power_on (U b r j : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (power U r j) b r r one)
      (rightMap (matId r) (orbit U b r j) r r one) r one := by
  ipra_binduct_upto j using [subst_same,subst_rightMap,subst_power,subst_matId,subst_orbit]
  · ipra_rw [power_zero,orbit_zero] using [subst_same,subst_rightMap]
    exact same_refl _ _ _
  · ipra_step [ih,_hi] using [subst_same,subst_rightMap,subst_power,subst_matId,subst_orbit]
    ipra_rw [power_succ,orbit_succ] using [subst_same,subst_rightMap]
    refine chain (assoc _ _ _ _ _ _ _) (chain (pre _ _ ih) ?_)
    exact chain (flip (assoc _ _ _ _ _ _ _))
      (chain (post _ _ (unit_central _ _)) (assoc _ _ _ _ _ _ _))

#print axioms power_zero
#print axioms power_succ
#print axioms unit_central
#print axioms power_central
#print axioms power_on

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
