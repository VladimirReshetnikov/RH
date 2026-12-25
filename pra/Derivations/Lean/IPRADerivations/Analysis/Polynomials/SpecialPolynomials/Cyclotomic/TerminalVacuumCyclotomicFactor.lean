import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicSeparation
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.Multiplication
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicExactDivides
import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicBinomialValue
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.Core.OrderTactics

/-! Exact division at a cyclotomic level supplies the factorization
used for both lower bounds at smaller levels and the monic residual
at the full conductor. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicFactor

open_ipra
open LeanProofs.IPRA.Analysis
open CyclotomicExactDivides (divisorList divisorDegree divisorMonic cyclotomicMonic exactAt)
open CyclotomicProgramTable (cyclotomicRow cyclotomicDegree)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (qmul evaluate horner_canonical)
open GaussianRationalLowerBounds (lower lower_congr cancel_bounded_product)
open GaussianRationalMetric (qsub bounded)
open GaussianRationalReciprocal (qone power bound_congr)
open GaussianRationalMonicReduction (singleton singleton_evaluation)
open TerminalVacuumCyclotomicPowers (generator)
open TerminalVacuumCyclotomicSeparation (clock precision denominator denominator_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (k z : PTm n) := evaluate (cyclotomicMonic k) z

def cofactor (k z : PTm n) := evaluate (divisorMonic k) z

ipra_subst factor [CyclotomicExactDivides.subst_cyclotomicMonic,GaussianRationalHorner.subst_evaluate]
ipra_subst cofactor [CyclotomicExactDivides.subst_divisorMonic,GaussianRationalHorner.subst_evaluate]

/-- A degree-zero monic value is the actual Gaussian unit. -/
theorem constant_monic (C m z : PTm n) (hm : Γ ⊢[PRAAx] m ≐ zero) :
    Γ ⊢[PRAAx] evaluate (CyclotomicRowsConstantBridge.monicList C m) z ≐ qone := by
  let D := CyclotomicRowsConstantBridge.monicList C m
  have len := (CyclotomicRowsConstantBridge.monic_list_length (Γ := Γ) C m).eqTrans (congrSucc hm)
  have read : Γ ⊢[PRAAx] evaluate D z ≐ GaussianRationalHorner.horner D z one :=
    congrAp3 GaussianRationalHorner.hornerF len (.eqRefl _) (.eqRefl _)
  exact read.eqTrans (by
    ipra_rw [GaussianRationalHorner.horner_succ D z zero, GaussianRationalHorner.horner_zero D z,
      CyclotomicRowsConstantBridge.monic_list_lead C m]
    ipra_gauss_eq)

/-- The computed monic cyclotomic polynomial and its computed proper
divisor product multiply to the binomial, even at the initial level. -/
theorem factorization (k z : PTm n) (hexact : Γ ⊢[PRAAx] exactAt k) :
    Γ ⊢[PRAAx] qsub (power z (succ k)) qone ≐ qmul (factor k z) (cofactor k z) := by
  refine (CyclotomicBinomialValue.binomial_value (succ k) z).eqSymm.eqTrans ?_
  ipra_cases zero_or_succ (divisorDegree k) as [noDegree,positive] with [hexact]
  · have constant : _ ⊢[PRAAx] cofactor k z ≐ qone := constant_monic _ _ z noDegree
    have singletonValue : (divisorDegree k ≐ zero) :: Γ ⊢[PRAAx] evaluate (singleton qone) z ≐ qone := (singleton_evaluation qone z).eqTrans
      (GaussianTranslatedNonconstant.recode_eq qone GaussianRationalSyntheticDivision.qone_canonical)
    exact (CyclotomicExactDivides.zero_case_factor k z noDegree).eqTrans
      (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) (singletonValue.eqTrans constant.eqSymm))
  · exact CyclotomicExactDivides.positive_factor k hexact (by
      ipra_le! with [CyclotomicExactDegree.cyclotomic_degree_phi (succ k) (Common.one_le_succ k),
        LeanProofs.IPRA.AnalyticNumberTheory.Order.phi_pos (Common.pos_of_one_le (Common.one_le_succ k))]) positive z

/-- A smaller computed monic factor has a uniform lower bound at the
full conductor once its exact polynomial cofactor is bounded. -/
theorem proper_factor (p P a j t Q : PTm n) (hP : Γ ⊢[PRAAx] le one P)
    (unitAct : Γ ⊢[PRAAx] gcd P a ≐ one) (small : Γ ⊢[PRAAx] lt (succ j) P)
    (hp : Γ ⊢[PRAAx] le (clock P t) p) (exactSmall : Γ ⊢[PRAAx] exactAt j)
    (hQ : Γ ⊢[PRAAx] le one Q) (cap : Γ ⊢[PRAAx] bounded (cofactor j (generator p P a)) Q one) :
    Γ ⊢[PRAAx] lower (factor j (generator p P a)) one (denominator P*Q) := by
  let z := generator p P a
  have apart := TerminalVacuumCyclotomicSeparation.proper_power p P a (succ j) t hP unitAct (Common.one_le_succ j) small hp
  exact GaussianBoundedInverseApartness.factor_lower (factor j z) (cofactor j z) one (denominator P) Q
    (denominator_positive P hP) hQ (lower_congr (factorization j z exactSmall) (.eqRefl _) (.eqRefl _) apart) cap

/-- The actual monic residual in the multiplication comparison is
small once the complete proper-divisor product is separated from zero. -/
theorem monic_residual (k p a t B : PTm n)
    (hp : Γ ⊢[PRAAx] le (clock (succ k) t) p) (hexact : Γ ⊢[PRAAx] exactAt k)
    (hB : Γ ⊢[PRAAx] le one B)
    (away : Γ ⊢[PRAAx] lower (cofactor k (generator p (succ k) a)) one B) :
    Γ ⊢[PRAAx] bounded
      (TerminalVacuumCyclotomicMultiplication.rootResidual (cyclotomicRow (succ k))
        (cyclotomicDegree (succ k)) p (succ k) a) B (unit (precision (succ k) t)) := by
  let z := generator p (succ k) a
  let W := unit (precision (succ k) t)
  have near := TerminalVacuumCyclotomicSeparation.period p (succ k) a t (Common.one_le_succ k) hp
  have product : Γ ⊢[PRAAx] bounded (qmul (factor k z) (cofactor k z)) one W :=
    bound_congr (factorization k z hexact) (.eqRefl _) (.eqRefl _) near
  exact bound_congr (.eqRefl _) (one_mul B) (.eqRefl _)
    (cancel_bounded_product (factor k z) (cofactor k z) one W B (horner_canonical _ _ _)
      (unit_positive _) hB away product)

#print axioms factorization
#print axioms proper_factor
#print axioms monic_residual

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicFactor
