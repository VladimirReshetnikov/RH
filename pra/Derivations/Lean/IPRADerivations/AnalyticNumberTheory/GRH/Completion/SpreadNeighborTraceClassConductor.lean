import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.Finite.FinalLevelPlaceCount
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassFactorPeriod
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassFactorDegree

/-! Evaluate the full cyclotomic power basis at the conductor used by
the cofinal prime program. Its width is the original place count.
The sine and cosine approximation clocks do not enter this integral
construction. The off-diagonal readback here is a finite product of
residue tests, with the diagonal reduced to an ordinary integer. -/

set_option autoImplicit false
set_option maxHeartbeats 145000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis

open SourceCoefficientReductionSignedScalar (signed signed_congr_parts subst_signed)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.FilteredEnumeration (rank rank_zero rank_succ sel_spec sel_rank)
open LeanProofs.IPRA.AnalyticNumberTheory.EulerProduct (eB inst2_e pB F₁ F₂ PP inst2_pB inst2_F₁ inst2_F₂)
open LeanProofs.IPRA.AnalyticNumberTheory.FactorVector (R R_succ subst_R subst_val)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (isP isP_01 prime_of_isP val val_dvd val_not_dvd val_eq_succ_pred_of_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} {i k p q : PTm n}

open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (fieldExponent placePeriod placePeriodExponent)
open BehrendOriginalPlaces (coefficient)
open FinalLevelPlaceCount (fullCount full_count_eq)
open CenteredGeometricPrimeModelGuard (totient_positive)
open GaussianPolynomialDeterminantTerms (cell)
open SpreadNeighborIntegral (integral)
open SpreadOrthogonalProjector (gram)
open SpreadMatrixTrace (same)

def powerBasis (q : PTm n) :=
  restrict (baseInput primeList) (scaleInput primeList powerList) (factorCount q) q (phi q)

def traceProduct (q i j : PTm n) :=
  ramanujan primeList powerList (factorCount q) q i j

ipra_subst powerBasis [subst_restrict,subst_factorCount,phi]
ipra_subst traceProduct [subst_ramanujan,subst_factorCount]

theorem basis_metric (hq : Γ ⊢[PRAAx] le one q) :
    let z := powerBasis q
    Γ ⊢[PRAAx] integral (form z) (phi q) ⋏
      same (form z) (gram (frame z) (height z) (phi q)) (phi q) (phi q) :=
  metric _ _ _ _ (totient_positive q hq)

theorem basis_entry {j : PTm n} (hi : Γ ⊢[PRAAx] lt i (phi q)) (hj : Γ ⊢[PRAAx] lt j (phi q)) :
    Γ ⊢[PRAAx] cell (form (powerBasis q)) i j ≐ traceProduct q i j :=
  product_entry _ _ _ _ hi hj

theorem conductor_positive (x : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] le one (conductor q x) := by
  unfold conductor
  exact Common.one_le_mul _ _ hq (by ipra_pos using [placePeriod])

theorem cofinal_degree (x : PTm n) (hq : Γ ⊢[PRAAx] le one q) (six : Γ ⊢[PRAAx] dvd (num 6) q) :
    let c := conductor q x
    Γ ⊢[PRAAx] (period (factorScan (factorCount c) c) ≐ c) ⋏
      (degree primeList powerList (factorCount c) c ≐ fullCount q x) ⋏
      (fullCount q x ≐ (coefficient (placePeriodExponent (fieldExponent x))*pw two (fieldExponent x))*phi q) := by
  have h := conductor_positive x hq
  exact .andI (factor_period h) (.andI (degree_phi h) (full_count_eq q x hq six))

theorem cofinal_diagonal (x : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hi : Γ ⊢[PRAAx] lt i (fullCount q x)) :
    Γ ⊢[PRAAx] cell (form (powerBasis (conductor q x))) i i ≐ signed (fullCount q x) zero :=
  (basis_entry hi hi).eqTrans (diagonal_phi i (conductor_positive x hq))

#print axioms cofinal_degree
#print axioms cofinal_diagonal
#print axioms basis_metric

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
