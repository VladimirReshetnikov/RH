import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicDivisorFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicResidualClock

/-! The stored cyclotomic polynomial has cofinally small residual
at the actual unit-labelled phase, assuming exact division through
the conductor. The lower bound on its full divisor product is proved
at the same clock. -/

set_option autoImplicit false
set_option maxHeartbeats 250000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicNativeResidual

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (subst_phasePrecisionFloor)
open CharacterRootSeparation (separationDenominator separationPrecision)
open CyclotomicExactDivides (cyclotomicExact exactAt exact_at_of subst_cyclotomicExact)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (bounded)
open GaussianRootSchedule (subst_binaryLength)
open TerminalVacuumCyclotomicCofactorCap (subst_uniformCap)
open TerminalVacuumCyclotomicDivisorFloor (factors)
open TerminalVacuumCyclotomicFactor (cofactor)
open TerminalVacuumCyclotomicMultiplication (rootResidual)
open TerminalVacuumCyclotomicPowers (generator subst_generator)
open TerminalVacuumCyclotomicResidualClock (clock reserve factorDenominator productDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem subst_factorDenominator {m : ℕ} (σ : Fin n → PTm m) (P : PTm n) :
    Syn.subst σ (factorDenominator P) = factorDenominator (Syn.subst σ P) := by
  simp only [factorDenominator,TerminalVacuumCyclotomicSeparation.denominator,separationDenominator,
    CharacterRootQuarterSeparation.halfTurnDenominator,CharacterRootQuarterFactors.separationFactor,
    pw,subst_ap2,PTm.subst_mul,subst_uniformCap,two,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

private theorem subst_clock {m : ℕ} (σ : Fin n → PTm m) (P t : PTm n) :
    Syn.subst σ (clock P t) = clock (Syn.subst σ P) (Syn.subst σ t) := by
  simp only [clock,TerminalVacuumCyclotomicSeparation.clock,TerminalVacuumCyclotomicPowers.subst_clock,
    TerminalVacuumCyclotomicSeparation.precision,TerminalVacuumCyclotomicSeparation.denominator,
    separationPrecision,separationDenominator,CharacterRootQuarterSeparation.halfTurnDenominator,
    CharacterRootQuarterFactors.separationFactor,CharacterRootQuarterProduct.fourthPowerBudget,
    CharacterRootComplement.complementProductBudget,CharacterRootPhaseCutoffs.productBudget,
    reserve,productDenominator,subst_factorDenominator,subst_binaryLength,subst_phasePrecisionFloor,
    pw,subst_ap2,PTm.subst_add,PTm.subst_mul,two,PTm.subst_num,PTm.subst_succ,PTm.subst_zero]

/-- Lower norm bound for the actual product of the computed proper
cyclotomic factors, with no additional cofactor premises. -/
theorem divisor_floor (k p a t : PTm n) (unitAct : Γ ⊢[PRAAx] gcd (succ k) a ≐ one)
    (hp : Γ ⊢[PRAAx] le (clock (succ k) t) p) (hexact : Γ ⊢[PRAAx] cyclotomicExact k) :
    Γ ⊢[PRAAx] lower (cofactor k (generator p (succ k) a)) one (productDenominator (succ k)) := by
  let S (b : PTm n) := Syn.shift b
  have late : Γ.map Fm.shift ⊢[PRAAx] le (clock (succ (S k)) (S t)) (S p) := by
    simpa only [Fm.shift,Syn.shift,S,subst_le,subst_clock,PTm.subst_succ] using hp.shift
  refine TerminalVacuumCyclotomicDivisorFloor.cofactor_floor k (generator p (succ k) a) (factorDenominator (succ k))
    (TerminalVacuumCyclotomicResidualClock.factor_denominator_positive _ (Common.one_le_succ k)) hexact ?_
  unfold factors
  ipra_enter [hi,live] with [hexact] using [subst_cyclotomicExact]
  let j : PTm (n+1) := var 0
  have read := Common.pos_of_one_le live
  have below : _ ⊢[PRAAx] lt (pred j) (S k) :=
    le_congr read (.eqRefl _) ((succ_monus_succ _ _).eqSymm.eqTrans hi)
  have apart := TerminalVacuumCyclotomicResidualClock.proper_factor (S k) (S p) (S a) (pred j) (S t)
    (Gcd.shift_coprime unitAct).wk.wk (lt_congr read (.eqRefl _) hi) late.wk.wk
    (exact_at_of (S k) (pred j) hexact below)
  simpa only [S,Syn.shift,subst_generator,subst_factorDenominator,PTm.subst_succ] using apart

/-- At every sufficiently late sample of every unit-labelled
cyclotomic generator, the original stored monic residual is at most
`1 / 2^t`. Exact division through this conductor is the only
cyclotomic algebra premise. -/
theorem residual (k p a t : PTm n) (unitAct : Γ ⊢[PRAAx] gcd (succ k) a ≐ one)
    (hp : Γ ⊢[PRAAx] le (clock (succ k) t) p) (hexact : Γ ⊢[PRAAx] cyclotomicExact (succ k)) :
    Γ ⊢[PRAAx] bounded (rootResidual (cyclotomicRow (succ k)) (cyclotomicDegree (succ k)) p (succ k) a)
      one (unit t) := by
  have earlier : Γ ⊢[PRAAx] cyclotomicExact k := by
    unfold cyclotomicExact
    ipra_enter [hi] with [hexact] using [subst_cyclotomicExact]
    exact exact_at_of (succ (Syn.shift k)) (var 0) hexact (lt_of_lt_of_le hi (le_succ_self _))
  exact TerminalVacuumCyclotomicResidualClock.residual k p a t hp
    (exact_at_of (succ k) k hexact (le_refl (succ k))) (divisor_floor k p a t unitAct hp earlier)

#print axioms divisor_floor
#print axioms residual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicNativeResidual
