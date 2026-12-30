import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceBalance

/-! # Trace from the leading coefficient in a monic quotient

For a monic polynomial F of positive degree m, let D be the
remainder of X F′ modulo F. The trace of multiplication by XG is
the coefficient of degree m−1 of GD modulo F. All three operations
use the stored rational rows. No root or separability data enter. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra


open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length entry_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsEulerRows (differentRows)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicRowsConstantBridge (rowList)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalMatrixTrace (trace)
open GaussianRationalRightMapRank (right_map_cell)
open RationalMonicVandermondeResidual (matrix_specialization_at)
open RationalMonicSplitProduct (productRemainder product_remainder_shape)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def derivativeProduct (F G m : PTm n) := productRemainder F G (differentRows F m) m
def leading (G m : PTm n) := entry (rowList G m) zero

ipra_subst derivativeProduct
ipra_subst leading

theorem dot_eq_leading (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hF : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] dot F G m m ≐ leading (derivativeProduct F G m) m := by
  let D := derivativeProduct F G m
  have shape : Γ ⊢[PRAAx] rowShape D m zero := product_remainder_shape _ _ _ _
  have ht := slot_range m zero hm
  have p := RationalMonicAction.product F G (differentRows F m) m hm len hF
  have e := (RationalSquareComposition.get p ht hm).eqTrans (right_map_cell _ _ _ _ _ _ _ ht hm)
  have u := matrix_specialization_at F D m _ zero (.andI hm (.andI hF shape)) ht hm
  exact (u.eqTrans e).eqSymm.eqTrans ((first_column F D m _ hm hF shape ht).eqTrans
    (entry_congr (.eqRefl _) (slot_complement m zero hm)))

theorem trace_derivative (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] trace (shifted F G m) m ≐ leading (derivativeProduct F G m) m :=
  (trace_dot F G m hm len hF hG).eqTrans (dot_eq_leading F G m hm len hF)

theorem trace_derivative_closed :
    let F : PTm 3 := var 0
    let G : PTm 3 := var 1
    let m : PTm 3 := var 2
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (le one m ⋏ length F ≐ m ⋏ rowShape F m zero ⋏ rowShape G m zero ⟶
        trace (shifted F G m) m ≐ leading (derivativeProduct F G m) m) :=
  closeUniv 3 (.impI (trace_derivative _ _ _ Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂))

#print axioms dot_eq_leading
#print axioms trace_derivative
#print axioms trace_derivative_closed

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
