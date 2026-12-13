import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSolverGenerator

/-! Form the two Krylov sequences U^j b and a U^i without diagonalizing
the local operator. Their common dimension is independent of the degree. -/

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

private def start : PTm 1 := fstT (var 0)
private def advance : PTm 3 :=
  rightMap (fstT (sndT (var 2))) (var 1) (sndT (sndT (var 2))) (sndT (sndT (var 2))) one
private def advanceDual : PTm 3 :=
  rightMap (var 1) (fstT (sndT (var 2))) one (sndT (sndT (var 2))) (sndT (sndT (var 2)))

def orbit (U b r j : PTm n) := ap2 (rec2 start advance) j (pairT b (pairT U r))
def dual (U a r i : PTm n) := ap2 (rec2 start advanceDual) i (pairT a (pairT U r))
ipra_subst orbit
ipra_subst dual

theorem orbit_zero (U b r : PTm n) : Γ ⊢[PRAAx] orbit U b r zero ≐ b := by
  refine (rec2_zero start advance (pairT b (pairT U r))).eqTrans ?_
  ipra_eval [start]

theorem orbit_succ (U b r j : PTm n) :
    Γ ⊢[PRAAx] orbit U b r (succ j) ≐ rightMap U (orbit U b r j) r r one := by
  refine (rec2_succ start advance j (pairT b (pairT U r))).eqTrans ?_
  ipra_eval [advance,orbit,subst_rightMap]

theorem dual_zero (U a r : PTm n) : Γ ⊢[PRAAx] dual U a r zero ≐ a := by
  refine (rec2_zero start advanceDual (pairT a (pairT U r))).eqTrans ?_
  ipra_eval [start]

theorem dual_succ (U a r i : PTm n) :
    Γ ⊢[PRAAx] dual U a r (succ i) ≐ rightMap (dual U a r i) U one r r := by
  refine (rec2_succ start advanceDual i (pairT a (pairT U r))).eqTrans ?_
  ipra_eval [advanceDual,dual,subst_rightMap]

theorem orbit_integral (p U b r j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] matIntegral p U r r) (hb : Γ ⊢[PRAAx] matIntegral p b r one) :
    Γ ⊢[PRAAx] matIntegral p (orbit U b r j) r one := by
  ipra_binduct_upto j using [subst_matIntegral,subst_orbit]
  · ipra_rw [orbit_zero] using [subst_matIntegral]
    exact hb
  · ipra_step [ih,_hi] with [hp,hu] using [Fermat.subst_prime,subst_matIntegral,subst_orbit]
    ipra_rw [orbit_succ] using [subst_matIntegral]
    exact matIntegral_rightMap hp hu ih

theorem dual_integral (p U a r i : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hu : Γ ⊢[PRAAx] matIntegral p U r r) (ha : Γ ⊢[PRAAx] matIntegral p a one r) :
    Γ ⊢[PRAAx] matIntegral p (dual U a r i) one r := by
  ipra_binduct_upto i using [subst_matIntegral,subst_dual]
  · ipra_rw [dual_zero] using [subst_matIntegral]
    exact ha
  · ipra_step [ih,_hi] with [hp,hu] using [Fermat.subst_prime,subst_matIntegral,subst_dual]
    ipra_rw [dual_succ] using [subst_matIntegral]
    exact matIntegral_rightMap hp ih hu

#print axioms orbit_zero
#print axioms orbit_succ
#print axioms dual_zero
#print axioms dual_succ
#print axioms orbit_integral
#print axioms dual_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeKrylov
