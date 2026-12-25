import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicPrimitiveCramer
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicCompositeRemainder

/-! The cofinal bound for the actual composite remainder gives a
finite Cramer bound for every stored coefficient. The sample clock
pays both the divisor comparison and the node separation. -/

set_option autoImplicit false
set_option maxHeartbeats 280000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCompositeCramer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CyclotomicCompositeDivides (dividesBinomial subst_dividesBinomial)
open CyclotomicCompositeStage (stage subst_stage)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open CyclotomicExactDivides (cyclotomicExact subst_cyclotomicExact)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr)
open TerminalVacuumCyclotomicCompositeRemainder (remainder cost subst_remainder)
open TerminalVacuumCyclotomicNativeResidual (subst_factorDenominator)
open TerminalVacuumCyclotomicPrimitiveCramer (coefficientCap)
open ReducedResidues (label unit_label)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes subst_nodes generator_at)
open TerminalVacuumCyclotomicVandermondeEval (valuesBounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "rowClock" => TerminalVacuumCyclotomicCompositeCofactor.clock

def observation (k P t : PTm n) := rowClock k P t+TerminalVacuumCyclotomicPairSeparation.clock P

private theorem subst_rowClock {m : ℕ} (σ : Fin n → PTm m) (k P t : PTm n) :
    Syn.subst σ (rowClock k P t) = rowClock (Syn.subst σ k) (Syn.subst σ P) (Syn.subst σ t) := by
  simp only [TerminalVacuumCyclotomicCompositeCofactor.clock,TerminalVacuumCyclotomicNativeResidual.subst_clock,
    TerminalVacuumCyclotomicPowers.subst_clock,PTm.subst_succ,PTm.subst_add]

private theorem subst_cost {m : ℕ} (σ : Fin n → PTm m) (k d : PTm n) :
    Syn.subst σ (cost k d) = cost (Syn.subst σ k) (Syn.subst σ d) := by
  simp only [cost,TerminalVacuumCyclotomicResidualClock.productDenominator,subst_factorDenominator,
    TerminalVacuumCyclotomicCofactorCap.subst_evaluationCap,TerminalVacuumCyclotomicCompositeRemainder.subst_quotient,
    PTm.subst_add,PTm.subst_succ,pw,subst_ap2]

/-- The actual finite evaluation list satisfies the uniform remainder
bound at every address. -/
theorem phase_values (k d p t : PTm n)
    (small : Γ ⊢[PRAAx] lt (succ d) (succ k)) (divides : Γ ⊢[PRAAx] dvd (succ d) (succ k))
    (late : Γ ⊢[PRAAx] le (rowClock k (succ d) t) p)
    (hexact : Γ ⊢[PRAAx] cyclotomicExact k) (h : Γ ⊢[PRAAx] dividesBinomial (stage k (succ d)) k) :
    Γ ⊢[PRAAx] valuesBounded (remainder k d) (nodes p (succ d)) (phi (succ d)) (cost k d) (unit t) := by
  unfold valuesBounded
  ipra_enter [hi] with [small,divides,late,hexact,h] using [subst_nodes,subst_remainder,subst_rowClock,subst_cost,
    subst_dividesBinomial,subst_stage,subst_cyclotomicExact,subst_unit,phi,subst_ap2,rem]
  ipra_scope i sh Δ shifting [k,d,p,t]
  let P := succ d'
  have positive : Δ ⊢[PRAAx] le one P := Common.one_le_succ d'
  have unitAct := unit_label P i positive hi
  have model := TerminalVacuumCyclotomicCompositeRemainder.remainder_bound k' d' p' (label P i) t'
    unitAct small divides late hexact h
  have read := GaussianRationalMonicReduction.evaluate_congr (.eqRefl (remainder k' d'))
    (generator_at p' P i positive hi).eqSymm
  exact bound_congr read (.eqRefl _) (.eqRefl _) model

/-- Every original coefficient is bounded with a numerator independent
of the chosen precision. -/
theorem coefficient_bound (k d i t : PTm n)
    (small : Γ ⊢[PRAAx] lt (succ d) (succ k)) (divides : Γ ⊢[PRAAx] dvd (succ d) (succ k))
    (hexact : Γ ⊢[PRAAx] cyclotomicExact k) (h : Γ ⊢[PRAAx] dividesBinomial (stage k (succ d)) k)
    (hi : Γ ⊢[PRAAx] lt i (phi (succ d))) :
    Γ ⊢[PRAAx] bounded (coefficient (remainder k d) (pred (phi (succ d))) i)
      (coefficientCap (succ d) (cost k d)) (unit t) := by
  let P := succ d
  let p := observation k P t
  have positive : Γ ⊢[PRAAx] le one P := Common.one_le_succ d
  have shape := (TerminalVacuumCyclotomicCompositeRemainder.stored (Γ := Γ) k d).andE₁.eqTrans
    (cyclotomic_degree_phi P positive)
  exact TerminalVacuumCyclotomicPrimitiveCramer.coefficient_bound (remainder k d) p P (cost k d) (unit t) i
    positive (le_add_left _ _) shape hi (unit_positive t)
    (phase_values k d p t small divides (le_add_right _ _) hexact h)

#print axioms phase_values
#print axioms coefficient_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCompositeCramer
