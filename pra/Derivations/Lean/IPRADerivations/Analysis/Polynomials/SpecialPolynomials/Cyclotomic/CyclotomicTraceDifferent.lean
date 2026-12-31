import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicShiftResidues
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceResidues
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceShift
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicSignedPowerBasis

/-! # The trace lattice and the cyclotomic different

For the signed coefficient column b in the power basis, the Ramanujan
matrix sends b to zero modulo D exactly when X Φ′ b is zero modulo D
in the cyclotomic quotient. Both directions work over composite moduli.
The proof cancels X^(P−φ(P)) by multiplying by X^φ(P). -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CyclotomicProgramTable (cyclotomicRow)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicEvaluation (coeffBody)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan (traceKernel testDiv_iff_numerators)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi phi_le_self)
open GaussianMonicTrace (derivativeProduct)
open GaussianPolynomialMonicCompanion (rowShape)
open RationalMonicAction (coefficientsZero subst_coefficientsZero shift_zero)
open RationalSignedPowerBasis (polynomial shaped)
open LeanProofs.IPRA.ZB (testDiv action actionArgs)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def product (G P : PTm n) := derivativeProduct (cyclotomicRow P) G (phi P)
def dividesProduct (b : ZB) (P y D : PTm n) :=
  coefficientsZero (product (polynomial b (phi P) y) P) (phi P) D

ipra_subst product
ipra_subst dividesProduct [subst_coefficientsZero,subst_product,phi,subst_ap2,
  RationalSignedPowerBasis.subst_polynomial]

theorem cancel_shift (k G D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ k)) zero) :
    let P := succ k
    Γ ⊢[PRAAx] Fm.iff (coefficientsZero (shiftedProduct G P) (phi P) D)
      (coefficientsZero (product G P) (phi P) D) := by
  intro P
  let m := phi P
  let F := cyclotomicRow P
  have iF := integral_basis P (Common.one_le_succ (Γ := Γ) k)
  refine .andI (.impI ?_) (.impI ?_)
  · exact shift_zero F (shiftedProduct G P) (product G P) m m D hD.wk iF.wk
      (matrix_restore k G hG.wk) Prf.hyp0
  · exact shift_zero F (product G P) (shiftedProduct G P) m (monus P m) D hD.wk iF.wk
      (matrix_shift k G hG.wk) Prf.hyp0

theorem different_criterion (k G D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ k)) zero) :
    let P := succ k
    Γ ⊢[PRAAx] Fm.iff (tests G P D) (coefficientsZero (product G P) (phi P) D) :=
  (moment_criterion k G D hD hG).iffTrans (cancel_shift k G D hD hG)

theorem trace_criterion (b : ZB) (k y D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    let P := succ k
    let m := phi P
    Γ ⊢[PRAAx] Fm.iff (le one (testDiv (action traceKernel b) m (actionArgs m P y) D))
      (dividesProduct b P y D) := by
  intro P m
  let G := polynomial b m y
  exact (testDiv_iff_numerators coeffBody b P m (input G P) y D
    (Common.one_le_succ k) (phi_le_self P) hD (reads_signed b P y)).iffTrans
      (different_criterion k G D hD (shaped b m y))

theorem trace_criterion_closed (b : ZB) :
    let P : PTm 3 := succ (var 0)
    let y : PTm 3 := var 1
    let D : PTm 3 := succ (var 2)
    let m := phi P
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (Fm.iff (le one (testDiv (action traceKernel b) m (actionArgs m P y) D))
        (dividesProduct b P y D)) :=
  closeUniv 3 (trace_criterion b _ _ _ (Common.one_le_succ _))

#print axioms cancel_shift
#print axioms different_criterion
#print axioms trace_criterion
#print axioms trace_criterion_closed

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
