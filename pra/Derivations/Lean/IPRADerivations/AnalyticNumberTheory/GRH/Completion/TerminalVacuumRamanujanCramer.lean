import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanMonic
import IPRADerivations.Core.OrderTactics

/-! Exact recovery uses the separated native primitive nodes. The
observation precision can increase while the coefficient remains fixed. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanCramer

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open CharacterRootSeparation (separationPrecision)
open CyclotomicExactDegree (cyclotomic_degree_phi)
open CyclotomicProgramTable (cyclotomicDegree subst_cyclotomicDegree)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_den)
open GaussianCoefficientL1 (sub_lookup)
open GaussianRationalHorner (evaluate qzero subst_evaluate)
open GaussianRationalMetric (bounded qsub subst_bounded)
open GaussianRationalMonicReduction (remainder_length)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalSlackRemoval (precision slack_removal_at)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalVacuumCyclotomicCofactorCap (subst_coefficientCap subst_evaluationCap)
open TerminalVacuumCyclotomicPrimitiveLabels (label below unit_label)
open TerminalVacuumCyclotomicPrimitiveNodes (nodes subst_nodes generator_at)
open TerminalVacuumCyclotomicVandermondeEval (valuesBounded)
open TerminalVacuumRamanujanMonic (difference difference_length subst_difference difference_at remainder cost clock subst_quotient)
open TerminalVacuumRamanujanPolynomial (subst_polynomial subst_tracePolynomial)
open TerminalVacuumRamanujanPolynomialEvaluation (scaledPolynomial subst_scaledPolynomial)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def later (P t : PTm n) := t+separationPrecision P

def observation (P N t : PTm n) := clock P N t+TerminalVacuumCyclotomicPairSeparation.clock P

private theorem subst_error {m : ℕ} (σ : Fin n → PTm m) (P : PTm n) :
    Syn.subst σ (TerminalVacuumRamanujanProjector.error P) =
      TerminalVacuumRamanujanProjector.error (Syn.subst σ P) := by
  simp only [TerminalVacuumRamanujanProjector.error,TerminalVacuumRamanujanModeMatrix.subst_pairBudget,
    TerminalVacuumRamanujanModeCollapse.subst_rowBudget,TerminalVacuumCyclotomicPowers.cap,
    PTm.subst_add,PTm.subst_mul,pw,subst_ap2,PTm.subst_num]

private theorem subst_cost {m : ℕ} (σ : Fin n → PTm m) (f : PTm 2) (k N x : PTm n) :
    Syn.subst σ (cost f k N x) = cost f (Syn.subst σ k) (Syn.subst σ N) (Syn.subst σ x) := by
  simp only [cost,TerminalVacuumRamanujanPolynomialEvaluation.cost,TerminalVacuumRamanujanPolynomialEvaluation.sourceCost,
    TerminalVacuumRamanujanPolynomialEvaluation.traceCost,subst_quotient,subst_coefficientCap,subst_evaluationCap,
    subst_polynomial,subst_tracePolynomial,subst_error,PTm.subst_succ,PTm.subst_pred,PTm.subst_add,PTm.subst_mul]

private theorem subst_clock {m : ℕ} (σ : Fin n → PTm m) (P N t : PTm n) :
    Syn.subst σ (clock P N t) = clock (Syn.subst σ P) (Syn.subst σ N) (Syn.subst σ t) := by
  simp only [clock,TerminalVacuumCyclotomicNativeResidual.subst_clock,
    TerminalVacuumRamanujanPolynomialEvaluation.observationClock,TerminalVacuumRamanujanProjector.clock,
    TerminalVacuumRamanujanSchedule.subst_phase,CharacterRootPhaseCutoffs.subst_phasePrecisionFloor,
    TerminalVacuumCyclotomicPowers.subst_clock,PTm.subst_add,PTm.subst_pred]

private theorem positive_label (P a : PTm n) (hP : Γ ⊢[PRAAx] le two P) (cop : Γ ⊢[PRAAx] gcd P a ≐ one) :
    Γ ⊢[PRAAx] a ≐ succ (pred a) := by
  refine .orE (zero_or_succ a) ?_ Prf.hyp0
  let Δ := (a ≐ zero) :: Γ
  have pos : Δ ⊢[PRAAx] P ≐ succ (pred P) := Common.pos_of_one_le (le_trans (le_succ_self one) hP.wk)
  have hd : (a ≐ zero) :: Γ ⊢[PRAAx] dvd P a :=
    dvd_congr Prf.hyp0.eqSymm (dvd_congr_left pos.eqSymm (dvd_zero (pred P)))
  have e := DiophantineNumberTheory.Coprime.eq_one_of_coprime_dvd pos cop.wk hd
  have diff : Δ ⊢[PRAAx] neg (one ≐ P) := Common.ne_of_lt (lt_of_lt_of_le (Order.lt_succ_of_le (le_refl one)) hP.wk)
  exact .botE _ (diff.impE e.eqSymm)

/-- Every primitive Vandermonde node reads the correct nonzero unit
label and satisfies the computed residual bound. -/
theorem values_at (f : PTm 2) (k N x p t : PTm n)
    (hP : Γ ⊢[PRAAx] le two (succ k))
    (width : Γ ⊢[PRAAx] succ N ≐ cyclotomicDegree (succ k))
    (late : Γ ⊢[PRAAx] le (clock (succ k) N t) p)
    (sep : Γ ⊢[PRAAx] le (separationPrecision (succ k)) t) :
    Γ ⊢[PRAAx] valuesBounded (difference f k N x) (nodes p (succ k)) (phi (succ k)) (cost f k N x) (unit t) := by
  unfold valuesBounded
  ipra_enter [hi] with [hP,width,late,sep] using [subst_difference,subst_nodes,subst_cost,subst_clock,subst_unit,
    subst_evaluate,subst_bounded,subst_entry,subst_cyclotomicDegree,TwistThetaGaussParseval.subst_separation_precision,
    phi,subst_ap2,two,one]
  ipra_scope i sh Δ shifting [k,N,x,p,t]
  let P := succ k'
  let a := label P i
  let A := pred a
  have h1 : Δ ⊢[PRAAx] le one P := Common.one_le_succ k'
  have unitAct := unit_label P i h1 hi
  have positive := positive_label P a hP unitAct
  have hA := lt_of_lt_of_le (lt_congr (.eqRefl A) positive.eqSymm (Order.lt_succ_of_le (le_refl A)))
    (le_of_lt (below P i hi))
  have cop : Δ ⊢[PRAAx] gcd (succ A) P ≐ one :=
    (DiophantineNumberTheory.GcdNormalize.congrGcd positive.eqSymm (.eqRefl P)).eqTrans
      (DiophantineNumberTheory.Coprime.gcd_comm_one positive unitAct)
  have phase : Δ ⊢[PRAAx] TerminalVacuumCyclotomicPowers.generator p' P (succ A) ≐
      TerminalVacuumCyclotomicPowers.generator p' P a := by
    ipra_congr (TerminalVacuumCyclotomicPowers.generator (var 0) (var 1) (var 2) : PTm 3)
      with [.eqRefl p',.eqRefl P,positive.eqSymm] using [TerminalVacuumCyclotomicPowers.subst_generator]
  have read := phase.eqTrans (generator_at p' P i h1 hi).eqSymm
  exact bound_congr (GaussianRationalMonicReduction.evaluate_congr (.eqRefl _) read)
    (.eqRefl _) (.eqRefl _) (difference_at f k' N' x' p' A t' width hA cop sep late)

/-- Cramer's bound holds at every requested dyadic denominator, with
an independent late enough phase and separation clock. -/
theorem coefficient_bound (f : PTm 2) (k N x i t : PTm n)
    (hP : Γ ⊢[PRAAx] le two (succ k))
    (width : Γ ⊢[PRAAx] succ N ≐ cyclotomicDegree (succ k))
    (hi : Γ ⊢[PRAAx] lt i (phi (succ k))) :
    Γ ⊢[PRAAx] bounded (coefficient (difference f k N x) (pred (phi (succ k))) i)
      (TerminalVacuumCyclotomicPrimitiveCramer.coefficientCap (succ k) (cost f k N x)) (unit t) := by
  let P := succ k
  let s := later P t
  let p := observation P N s
  have h1 : Γ ⊢[PRAAx] le one P := Common.one_le_succ k
  have floors : Γ ⊢[PRAAx] le (separationPrecision P) s := le_add_left _ _
  have late : Γ ⊢[PRAAx] le (clock P N s) p := le_add_right _ _
  have len := (difference_length (Γ := Γ) f k N x).eqTrans (cyclotomic_degree_phi P h1)
  have estimate := TerminalVacuumCyclotomicPrimitiveCramer.coefficient_bound (difference f k N x) p P
    (cost f k N x) (unit s) i h1 (le_add_left _ _) len hi (unit_positive s)
    (values_at f k N x p s hP width late floors)
  have widen : Γ ⊢[PRAAx] le (unit t) (unit s) :=
    le_congr (Common.mul_one_right (unit t)) (pw_add two t (separationPrecision P)).eqSymm
      (mul_le_mul_left (unit t) (unit_positive (separationPrecision P)))
  exact bounded_radius_mono_den (unit_positive t) widen estimate

#print axioms values_at
#print axioms coefficient_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanCramer
