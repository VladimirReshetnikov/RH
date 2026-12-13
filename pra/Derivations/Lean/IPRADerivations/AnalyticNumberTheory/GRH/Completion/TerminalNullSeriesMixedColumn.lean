import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedMatrix
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedDivisibility

/-! All off-lattice source degrees in a coupling are automatically
divisible by p. This holds after summing over any number of sites. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open Primes (prime)
open RationalPolynomialProductGaussianEmbedding (contribution subst_contribution contribution_body_at)
open RationalPolynomialPowers (power subst_power)
open RationalFiniteFubini (rowFirst columnFirst column subst_column row_sum_at)
open GaussianRationalFubini (row_body_at column_body_at row_entry column_entry)
open RationalArithmetic (multiply subst_multiply)
open RationalGaussianEmbedding (scalarZero)
open TerminalJetExponential (coefficients subst_coefficients)
open private integral_congr from IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem clears_congr {p c x y : PTm n} (h : Γ ⊢[PRAAx] x ≐ y) (a : Γ ⊢[PRAAx] clears p c y) :
    Γ ⊢[PRAAx] clears p c x :=
  integral_congr p (RationalAlgebra.multiply_congr (.eqRefl _) h) a

theorem clears_zero (p c : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] clears p c scalarZero :=
  integral_congr _ (TerminalJetExponential.multiply_zero_right _) (TerminalJetExponential.zero_integral _ hp)

def degreeColumn (p e N X Y h k d : PTm n) :=
  RationalFiniteFubini.column degreeMatrix d h (pairT (linkData p e N X Y) k)
ipra_subst degreeColumn

theorem mixed_column (p e N X Y h k d : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hx : Γ ⊢[PRAAx] integralVariables p N X h)
    (hy : Γ ⊢[PRAAx] integralVariables p N Y h)
    (hk : Γ ⊢[PRAAx] le k N)
    (mixed : Γ ⊢[PRAAx] lt k d ⋎ neg (dvd (pw p e) d)) :
    Γ ⊢[PRAAx] clears p one (degreeColumn p e N X Y h k d) := by
  refine clears_sum _ _ _ _ _ hp ?_
  ipra_enter [hi] with [hp,hx,hy,hk,mixed] using [subst_pairT,subst_linkData,Fermat.subst_prime,
    subst_integralVariables]
  rw [← column_body_at]
  refine clears_congr ((column_entry _ _ _ _).eqTrans (degree_cell_at _ _ _ _ _ _ _ _)) ?_
  unfold degreeCell
  ipra_scope i sh Δ shifting [k,d]
  ipra_cases (lt_or_le k' d') as [late,early] with [hp,hx,hy,hk,mixed,hi]
  · exact clears_congr (RationalPolynomialProductGaussianEmbedding.contribution_outside _ _ _ _ _ late)
      (clears_zero _ _ hp)
  have bad : _ ⊢[PRAAx] neg (dvd (pw (Syn.shift p) (Syn.shift e)) d') :=
    .orE mixed (le_lt_absurd _ early.wk Prf.hyp0) Prf.hyp0
  exact clears_congr (RationalPolynomialProductGaussianEmbedding.contribution_inside _ _ _ _ _ early)
    (clears_product _ _ _ _ hp (mixed_power_clears _ _ _ _ _ hp
      (integral_variable _ _ _ _ _ hx hi) (le_trans early hk) bad)
      (TerminalJetExponential.padded_integral _ _ _ _ hp (integral_variable _ _ _ _ _ hy hi)))

#print axioms clears_congr
#print axioms clears_zero
#print axioms mixed_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
