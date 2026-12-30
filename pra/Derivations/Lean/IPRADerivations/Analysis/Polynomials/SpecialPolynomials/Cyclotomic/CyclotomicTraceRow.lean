import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceDerivative
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceRow

/-! # The trace numerators as one multiplication row

For m = φ(P) the multiplier is X^(P−m) G times X Φ′ modulo Φ.
The entry at column i in its highest power row is precisely
the numerator used by the original program at index m−1−i. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable (cyclotomicRow)
open GaussianMonicTrace (blockMatrix leading_in_row)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot)
open GaussianPolynomialDeterminantTerms (cell)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def matrix (G P : PTm n) :=
  blockMatrix (cyclotomicRow P) G (phi P) (monus P (phi P))

ipra_subst matrix

theorem moment_in_row (b G i : PTm n)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (hi : Γ ⊢[PRAAx] lt i (phi (succ b))) :
    let P := succ b
    Γ ⊢[PRAAx] moment G P (slot (phi P) i) ≐ cell (matrix G P) (slot (phi P) zero) i := by
  have h := basis _ (Common.one_le_succ (Γ := Γ) b)
  exact (reversed_moment b G i hG hi).eqTrans
    (leading_in_row _ G _ _ i h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ hG hi)

theorem moment_in_row_closed :
    let P : PTm 3 := succ (var 0)
    let G : PTm 3 := var 1
    let i : PTm 3 := var 2
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (rowShape G (phi P) zero ⋏ lt i (phi P) ⟶
        moment G P (slot (phi P) i) ≐ cell (matrix G P) (slot (phi P) zero) i) :=
  closeUniv 3 (.impI (moment_in_row _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂))

#print axioms moment_in_row
#print axioms moment_in_row_closed

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
