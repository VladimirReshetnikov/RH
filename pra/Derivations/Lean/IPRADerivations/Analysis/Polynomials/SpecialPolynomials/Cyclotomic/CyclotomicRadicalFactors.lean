import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockCarry
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalPowerColumnAction
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalUnit

/-! # Coefficient operators for the radical multiplication table

When the radical exponents cross the degree, the carry applies the
radicand operator to the reduced cyclotomic product. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.CyclotomicPowerColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable (cyclotomicRow subst_cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_positive)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open RationalBlockCarry (factor factor_zero factor_one)
open RationalCyclicAction (commutes)
open RationalMatrixAlgebra
open RationalPowerColumn (operator subst_operator operator_commute operator_mul ascending ascending_standard)
open RationalStarAlgebraTraceForm (stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P c : PTm n}

def op (P G : PTm n) := operator (cyclotomicRow P) G (phi P)

ipra_subst op [subst_operator,subst_cyclotomicRow,phi]

theorem op_commute (G H : PTm n) (hP : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] commutes (op P G) (op P H) (phi P) := by
  have h := modulus_data hP
  exact operator_commute _ G H _ (phi_positive hP) h.andE₁ h.andE₂

private theorem op_basis (b : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hc : Γ ⊢[PRAAx] lt c (phi P)) :
    Γ ⊢[PRAAx] matEq (matMul (op P (basis (phi P) b)) (stdCol (phi P) c) (phi P) (phi P) one)
      (ascending (reduced P b c) (phi P)) (phi P) one := by
  have h := modulus_data hP
  refine matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm (ascending_standard hc))) ?_
  exact operator_mul _ (basis (phi P) b) (basis (phi P) c) _ (phi_positive hP) h.andE₁ h.andE₂

theorem factor_reduced (A b : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hc : Γ ⊢[PRAAx] lt c (phi P)) :
    Γ ⊢[PRAAx] matEq
      (matMul (factor (op P A) (op P (basis (phi P) b)) (phi P) zero)
        (stdCol (phi P) c) (phi P) (phi P) one)
      (ascending (reduced P b c) (phi P)) (phi P) one :=
  matEq_trans (matMul_congr_left _ _ _ _ (factor_zero _ _ _)) (op_basis b hP hc)

theorem factor_wrapped (A b : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (hc : Γ ⊢[PRAAx] lt c (phi P)) :
    Γ ⊢[PRAAx] matEq
      (matMul (factor (op P A) (op P (basis (phi P) b)) (phi P) one)
        (stdCol (phi P) c) (phi P) (phi P) one)
      (ascending (wrapped P A b c) (phi P)) (phi P) one := by
  have h := modulus_data hP
  refine matEq_trans (matMul_congr_left _ _ _ _ (factor_one _ _ _)) ?_
  refine matEq_trans (matMul_assoc _ _ _ _ _ _ _) ?_
  refine matEq_trans (matMul_congr_right _ _ _ _ (op_basis b hP hc)) ?_
  exact operator_mul _ A (reduced P b c) _ (phi_positive hP) h.andE₁ h.andE₂

#print axioms subst_op
#print axioms op_commute
#print axioms factor_reduced
#print axioms factor_wrapped

end LeanProofs.IPRA.Analysis.CyclotomicPowerColumn
