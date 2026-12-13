import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerIdentityRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerDigitsEmpty
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPowerMonoEmpty

/-! The degree-zero law is the unit term, for every row and any alphabet size. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem coefficient_law_zero (p F S H M d N i X a j : PTm n)
    (hj : Γ ⊢[PRAAx] lt j (pw (succ d) N)) :
    Γ ⊢[PRAAx] coefficientLaw p F S H M d N i X a zero j := by
  unfold coefficientLaw
  ipra_enter [hz] with [hj]
  have h := zero_degree_index d N j hj hz
  have c := (multinomial_empty _ _).impE hz
  have u := lift_monomial_empty p F S H X a _ _ hz
  ipra_rw [c,u,h] using [subst_coeff,subst_scalarVector]
  exact coeff_power_zero _ _ _ _ _

theorem all_coefficients_zero (p F S H M d N i X a : PTm n) :
    Γ ⊢[PRAAx] allCoefficients p F S H M d N i X a zero := by
  apply all_coefficients_of
  ipra_enter [hj] using [subst_coefficientLaw]
  exact coefficient_law_zero _ _ _ _ _ _ _ _ _ _ _ hj

#print axioms coefficient_law_zero
#print axioms all_coefficients_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
