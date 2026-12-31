import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicLeadingResidues
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicTraceRow
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.TraceKernelDivisibility

/-! # Divisibility of the original cyclotomic trace numerators

For P positive, take m = φ(P). The m trace numerators vanish modulo D
exactly when the coefficients of X^(P−m) G X Φ′ vanish modulo D in
the cyclotomic quotient. Reversal of the m tests is an involution. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
  (numeratorsZero subst_numeratorsZero numerators_zero_at)
open CyclotomicProgramTable (cyclotomicRow cyclotomic_row_integer)
open CyclotomicRowsIntegerCompanion (integerRows)
open GaussianMonicTrace (blockProduct)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot_range slot_complement)
open RationalMonicAction (coefficientsZero leadingRowZero leading_zero_at leading_criterion
  subst_leadingRowZero)
open SpreadNeighborIntegralResidue (holds subst_holds)
open TerminalVacuumCyclotomicEmbeddingTrace (coefficients degree subst_coefficients)
open TerminalVacuumCyclotomicEvaluation (coeffBody)
open TerminalVacuumZetaCoordinate (numerator subst_data)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def input (G P : PTm n) := pairT (coefficients G P) (degree P)
def tests (G P D : PTm n) := numeratorsZero coeffBody P (phi P) (input G P) D
def shiftedProduct (G P : PTm n) :=
  blockProduct (cyclotomicRow P) G (phi P) (monus P (phi P))

ipra_subst input [degree,phi,subst_ap2,subst_coefficients]
ipra_subst tests [phi,subst_ap2,subst_input,subst_numeratorsZero]
ipra_subst shiftedProduct
ipra_subst moment [numerator,GaussianRationalFiniteSum.subst_sum,subst_data,degree,phi,
  subst_ap2,subst_coefficients]

theorem integral_basis (P : PTm n) (hp : Γ ⊢[PRAAx] le one P) :
    Γ ⊢[PRAAx] integerRows (cyclotomicRow P) (phi P) zero :=
  SpreadNeighborOrderEvaluation.change_count
    (CyclotomicExactDegree.cyclotomic_degree_phi P hp) (cyclotomic_row_integer P)

theorem row_of_tests (b G D : PTm n)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (t : Γ ⊢[PRAAx] tests G (succ b) D) :
    Γ ⊢[PRAAx] leadingRowZero (matrix G (succ b)) (phi (succ b)) D := by
  unfold leadingRowZero
  ipra_enter [hi] with [hG,t] using
    [subst_matrix,subst_rowShape,subst_tests,phi,subst_ap2]
  ipra_scope i sh Δ
  ipra_rw [← moment_in_row (sh b) (sh G) i hG hi] using [subst_holds]
  exact numerators_zero_at coeffBody (succ (sh b)) _ (input (sh G) (succ (sh b)))
    _ _ t (slot_range _ i hi)

theorem tests_of_row (b G D : PTm n)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero)
    (h : Γ ⊢[PRAAx] leadingRowZero (matrix G (succ b)) (phi (succ b)) D) :
    Γ ⊢[PRAAx] tests G (succ b) D := by
  unfold tests numeratorsZero
  ipra_enter [hk] with [hG,h] using
    [subst_input,subst_rowShape,subst_leadingRowZero,subst_matrix,phi,subst_ap2]
  ipra_scope k sh Δ
  let P := succ (sh b)
  have e := moment_in_row (sh b) (sh G) _ hG (slot_range (phi P) k hk)
  ipra_rw [slot_complement _ k hk] at e using [subst_moment]
  change Δ ⊢[PRAAx] holds (moment (sh G) P k) (sh D) zero
  ipra_rw [e] using [subst_holds]
  exact leading_zero_at _ _ _ _ h (slot_range _ _ hk)

theorem moment_criterion (b G D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hG : Γ ⊢[PRAAx] rowShape G (phi (succ b)) zero) :
    let P := succ b
    Γ ⊢[PRAAx] Fm.iff (tests G P D) (coefficientsZero (shiftedProduct G P) (phi P) D) := by
  intro P
  refine Prf.iffTrans ?_ (leading_criterion (cyclotomicRow P) (shiftedProduct G P) (phi P) D
    hD (integral_basis P (Common.one_le_succ b)))
  exact .andI (.impI (row_of_tests b G D hG.wk Prf.hyp0))
    (.impI (tests_of_row b G D hG.wk Prf.hyp0))

theorem moment_criterion_closed :
    let P : PTm 3 := succ (var 0)
    let G : PTm 3 := var 1
    let D : PTm 3 := succ (var 2)
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (rowShape G (phi P) zero ⟶
        Fm.iff (tests G P D) (coefficientsZero (shiftedProduct G P) (phi P) D)) :=
  closeUniv 3 (.impI (moment_criterion _ _ _ (Common.one_le_succ _) Prf.hyp0))

#print axioms integral_basis
#print axioms row_of_tests
#print axioms tests_of_row
#print axioms moment_criterion_closed

end LeanProofs.IPRA.Analysis.CyclotomicTraceDerivative
