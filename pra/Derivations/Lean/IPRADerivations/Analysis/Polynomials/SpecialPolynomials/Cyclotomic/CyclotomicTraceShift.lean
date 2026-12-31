import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicOrbitProduct
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceRow
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.Exactness

/-! # Cancelling the initial shift of the cyclotomic trace block

The matrix whose top row gives the reversed trace numerators has
an extra factor X^(P−φ(P)). Multiplying it by X^φ(P) recovers
the action of G X Φ′, also for conductors of degree one. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi phi_le_self)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open CyclotomicProgramTable (cyclotomicRow)
open CyclotomicRowsConstantBridge (monicList subst_monicList)
open CyclotomicRowsEulerRows (differentRows)
open GaussianMonicTrace (derivativeProduct orbitOperator shifted_product restore_product)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPowerFactorMonicQuotient (zeroRemainder subst_zeroRemainder)
open RationalMonicAction (action)
open RationalSquareComposition (same mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def unshiftedMatrix (G P : PTm n) :=
  action (cyclotomicRow P) (derivativeProduct (cyclotomicRow P) G (phi P)) (phi P)

ipra_subst unshiftedMatrix

theorem period_divides (b : PTm n) :
    let P := succ b
    Γ ⊢[PRAAx] zeroRemainder (monicList (cyclotomicRow P) (phi P)) (phi P) b := by
  intro P
  have hp := Common.one_le_succ (Γ := Γ) b
  have d := CyclotomicExactDegree.cyclotomic_degree_phi P hp
  have hm := CyclotomicCompositeValues.phi_degree_positive P hp
  ipra_rw [← d] using [subst_zeroRemainder,subst_monicList]
  exact CyclotomicExactDivides.cyclotomic_divides b (TerminalVacuumCyclotomicExactness.exact_at b) hm

theorem matrix_shift (b G : PTm n) (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero) :
    let P := succ b
    let m := phi P
    Γ ⊢[PRAAx] same (mul (orbitOperator (cyclotomicRow P) m (monus P m)) (unshiftedMatrix G P) m)
      (matrix G P) m := by
  intro P m
  have h := basis P (Common.one_le_succ (Γ := Γ) b)
  exact shifted_product _ G (differentRows (cyclotomicRow P) m) m (monus P m)
    h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ hG

theorem matrix_restore (b G : PTm n) (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero) :
    let P := succ b
    let m := phi P
    Γ ⊢[PRAAx] same (mul (orbitOperator (cyclotomicRow P) m m) (matrix G P) m)
      (unshiftedMatrix G P) m := by
  intro P m
  have h := basis P (Common.one_le_succ (Γ := Γ) b)
  have e : Γ ⊢[PRAAx] monus P m+m ≐ P :=
    (add_comm _ _).eqTrans (eq_add_of_le (phi_le_self P)).eqSymm
  exact restore_product _ G (differentRows (cyclotomicRow P) m) m b (monus P m) m
    h.andE₁ h.andE₂.andE₁ h.andE₂.andE₂ hG e (period_divides b)

theorem matrix_restore_closed :
    let P : PTm 2 := succ (var 0)
    let G : PTm 2 := var 1
    let m := phi P
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 2
      (rowShape G m zero ⟶ same (mul (orbitOperator (cyclotomicRow P) m m) (matrix G P) m)
        (unshiftedMatrix G P) m) :=
  closeUniv 2 (.impI (matrix_restore _ _ Prf.hyp0))

#print axioms period_divides
#print axioms matrix_shift
#print axioms matrix_restore
#print axioms matrix_restore_closed

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
