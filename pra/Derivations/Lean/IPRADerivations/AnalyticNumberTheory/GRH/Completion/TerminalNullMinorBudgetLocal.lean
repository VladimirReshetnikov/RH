import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetFrames

/-! The constructed matrices have their scheduled determinant
prices and satisfy every local rate inequality. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open Primes (prime)
open RationalPrimeValuation (nonzero subst_nonzero subst_value)
open Blend (realNonzero subst_realNonzero)
local notation "ν" => RationalPrimeValuation.value
open RationalDeterminantPrimeIntegral (integralMatrix inverseAgreement)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

theorem matrix_price (D I A B s h : PTm n) (hp : Γ ⊢[PRAAx] prime a.p)
    (hs : Γ ⊢[PRAAx] lt s a.Q) (hh : Γ ⊢[PRAAx] lt h a.N)
    (ha : Γ ⊢[PRAAx] integralMatrix a.p (cell A s h) h)
    (hb : Γ ⊢[PRAAx] integralMatrix a.p (cell B s h) h)
    (inv : Γ ⊢[PRAAx] inverseAgreement (cell A s h) (cell B s h) h) :
    Γ ⊢[PRAAx] priced a.p (scalarDet (cell (matrices a D I A) s h) h) (cell (fees a D I) s h) := by
  ipra_rw [matrices_at a D I A s h hs hh] using [subst_scalarDet,subst_priced]
  exact priced_congr (.eqRefl _) (fees_at a D I s h hs hh)
    (scaled_price a.p (cell A s h) (cell B s h) _ h hp ha hb inv)

theorem matrix_rate (D I s h : PTm n) (hp : Γ ⊢[PRAAx] prime a.p)
    (hd : Γ ⊢[PRAAx] le one D) (hs : Γ ⊢[PRAAx] lt s a.Q) (hh : Γ ⊢[PRAAx] lt h a.N) :
    Γ ⊢[PRAAx] le (pw a.p a.J * D * cell (fees a D I) s h) (I * frame a s h) := by
  ipra_rw [fees_at a D I s h hs hh,exponents_at a D I s h hs hh] using [subst_weight]
  exact rate_at a D I s h hp hd

#print axioms matrix_price
#print axioms matrix_rate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorBudget
