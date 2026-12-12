import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicNativeResidual

/-! The finite phase-sum comparison for computed cyclotomic
multiplication uses the computed residual clock. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicNativeProduct

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicExactDivides (cyclotomicExact)
open CyclotomicProgramMonicLists (tail_rows_length tail_rows_shape)
open CyclotomicProgramTable (cyclotomicList cyclotomicRow cyclotomicDegree)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianUniformFiniteSumBound (summandsBounded)
open RationalMonicSplitProduct (productRemainder)
open TerminalVacuumCyclotomicEvaluation (coeffBody)
open TerminalVacuumCyclotomicMultiplication (coefficients observation quotientValue value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clock (P t : PTm n) := TerminalVacuumCyclotomicResidualClock.clock P t+
  TerminalVacuumCyclotomicPowers.clock (pred (cyclotomicDegree P)) t

def coefficientBounds (G m A : PTm n) : Fm PTm n :=
  summandsBounded coeffBody (succ (pred m)) (pairT (coefficients G m) (pred m)) A one

/-- At the common cofinal observation, the literal phase sums respect
the original multiplication-remainder program up to the displayed
coefficient and quotient costs. -/
theorem observed_product (k G H p a t A Q U V : PTm n)
    (unitAct : Γ ⊢[PRAAx] gcd (succ k) a ≐ one)
    (hp : Γ ⊢[PRAAx] le (clock (succ k) t) p)
    (hexact : Γ ⊢[PRAAx] cyclotomicExact (succ k)) :
    let P := succ k
    let m := cyclotomicDegree P
    let F := cyclotomicRow P
    let R := productRemainder F G H m
    let cost := succ (pred m)*A
    (Γ ⊢[PRAAx] bounded (quotientValue F G H m p P a) Q one) →
    (Γ ⊢[PRAAx] bounded (value G m p P a) U one) →
    (Γ ⊢[PRAAx] bounded (observation H m p P a) V one) →
    (Γ ⊢[PRAAx] coefficientBounds G m A) → (Γ ⊢[PRAAx] coefficientBounds H m A) →
    (Γ ⊢[PRAAx] coefficientBounds R m A) →
    (Γ ⊢[PRAAx] distanceBounded (qmul (observation G m p P a) (observation H m p P a))
      (observation R m p P a) (V*cost+U*cost+Q+cost) (unit t)) := by
  intro P m F R cost quotient left right gc hc rc
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ k
  have hm := CyclotomicCompositeValues.phi_degree_positive P hP
  have small := TerminalVacuumCyclotomicNativeResidual.residual k p a t unitAct
    (le_trans (le_add_right _ _) hp) hexact
  have bill : Γ ⊢[PRAAx] V*cost+U*cost+one*Q+cost ≐ V*cost+U*cost+Q+cost :=
    congrAdd (congrAdd (.eqRefl _) (one_mul Q)) (.eqRefl _)
  exact distance_congr (.eqRefl _) (.eqRefl _) bill (.eqRefl _)
    (TerminalVacuumCyclotomicMultiplication.observed_product F G H m p P a t A one Q U V
      hm (tail_rows_length (cyclotomicList P)) (tail_rows_shape (cyclotomicList P)) hP
      (le_trans (le_add_left _ _) hp) small quotient left right gc hc rc)

#print axioms observed_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicNativeProduct
