import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerCoeffStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerIdentityZero

/-! Exact multinomial formula for the coefficients of a power of a substituted linear form. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at
  weightedCoordinate coordinateBody coordinate_body_at scalarVector subst_scalarVector scalar_vector_at)
open HeckeColengthResidueAlgebra (product_congr packed_vectors_eq_of_entries)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem all_coefficients (p F S H M d N i X a k : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (row : Γ ⊢[PRAAx] normalizedRow (pw p (succ H)) F M i X a N)
    (hk : Γ ⊢[PRAAx] le k d) :
    Γ ⊢[PRAAx] allCoefficients p F S H M d N i X a k := by
  ipra_induct_upto k using [subst_allCoefficients]
  · exact all_coefficients_zero _ _ _ _ _ _ _ _ _ _
  · ipra_step [ih,ht] with [hp,hF,row,hk] using [subst_prime,subst_normalizedRow,subst_allCoefficients]
    exact advance_coefficients _ _ _ _ _ _ _ _ _ _ _ hp hF row ih (le_trans ht hk)

/-- No inversion of a factorial or of the degree in the lifted algebra is required. -/
theorem power_coefficient (p F S H M d N i X a k j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (row : Γ ⊢[PRAAx] normalizedRow (pw p (succ H)) F M i X a N)
    (hk : Γ ⊢[PRAAx] le k d) (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N))
    (deg : Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) j N) N ≐ k) :
    let q := pw p (succ H)
    let A := degreeCounts (succ d) j N
    Γ ⊢[PRAAx] coeff q F (power p F S H (linear M d N i) k) j ≐
      scalarVector q F (multinomial A N) (liftMonomial p F S H X a A N) :=
  (coefficient_law_at _ _ _ _ _ _ _ _ _ _ _ _ (all_coefficients _ _ _ _ _ _ _ _ _ _ _ hp hF row hk)
    hj).impE deg

#print axioms all_coefficients
#print axioms power_coefficient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
