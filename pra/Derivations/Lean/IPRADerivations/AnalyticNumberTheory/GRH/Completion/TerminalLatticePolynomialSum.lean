import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticePolynomialPowers

/-! Evaluate a column of descending coefficients at a matrix.
Keeping the truncation index independent of the degree gives the
prefix identity needed for the action on a vector. -/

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
open SpreadCodedMatrixAlgebra (matAdd matAdd_at subst_matAdd matScale matScale_at subst_matScale
  matAdd_congr matScale_congr rightMap_add_left rightMap_add_right rightMap_scale_left rightMap_scale_right)
open GaussianRationalHorner (qzero qadd qmul)
open GaussianPolynomialMultiplicationMatrix (slot slot_range subst_slot)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_congr qadd_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def term (U B r m j : PTm n) :=
  matScale (cell B j zero) (power U r (slot m j)) r r

private def empty : PTm 1 :=
  let r := fstT (sndT (var 0))
  matScale qzero (matId r) r r

private def accumulate : PTm 3 :=
  let U := fstT (fstT (var 2))
  let B := sndT (fstT (var 2))
  let r := fstT (sndT (var 2))
  let m := sndT (sndT (var 2))
  matAdd (var 1) (term U B r m (var 0)) r r

def accum (U B r m k : PTm n) :=
  ap2 (rec2 empty accumulate) k (pairT (pairT U B) (pairT r m))

def polynomial (U B r m : PTm n) := accum U B r m m

ipra_subst term
ipra_subst accum
ipra_subst polynomial

theorem accum_zero (U B r m : PTm n) :
    Γ ⊢[PRAAx] accum U B r m zero ≐ matScale qzero (matId r) r r := by
  refine (rec2_zero empty accumulate (pairT (pairT U B) (pairT r m))).eqTrans ?_
  ipra_eval [empty,subst_matScale,subst_matId]

theorem accum_succ (U B r m k : PTm n) :
    Γ ⊢[PRAAx] accum U B r m (succ k) ≐ matAdd (accum U B r m k) (term U B r m k) r r := by
  refine (rec2_succ empty accumulate k (pairT (pairT U B) (pairT r m))).eqTrans ?_
  ipra_eval [accumulate,accum,subst_term,subst_matAdd]

theorem scale_central (c : PTm n) {U Z r : PTm n} (h : Γ ⊢[PRAAx] central U Z r) :
    Γ ⊢[PRAAx] central U (matScale c Z r r) r :=
  chain (rightMap_scale_right _ _ _ _ _ _) (chain (matScale_congr (.eqRefl c) h)
    (flip (rightMap_scale_left _ _ _ _ _ _)))

theorem sum_central {U Z W r : PTm n} (h : Γ ⊢[PRAAx] central U Z r)
    (g : Γ ⊢[PRAAx] central U W r) : Γ ⊢[PRAAx] central U (matAdd Z W r r) r :=
  chain (rightMap_add_right _ _ _ _ _ _) (chain (matAdd_congr h g)
    (flip (rightMap_add_left _ _ _ _ _ _)))

theorem polynomial_central (U B r m : PTm n) :
    Γ ⊢[PRAAx] central U (polynomial U B r m) r := by
  suffices ∀ k, Γ ⊢[PRAAx] central U (accum U B r m k) r from this m
  intro k
  ipra_binduct_upto k using [subst_central,subst_accum]
  · ipra_rw [accum_zero] using [subst_central]
    exact scale_central _ (unit_central _ _)
  · ipra_step [ih,_hk] using [subst_central,subst_accum]
    ipra_rw [accum_succ] using [subst_central]
    exact sum_central ih (scale_central _ (power_central _ _ _))

#print axioms accum_zero
#print axioms accum_succ
#print axioms scale_central
#print axioms sum_central
#print axioms polynomial_central

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticePolynomial
