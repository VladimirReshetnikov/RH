import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.TerminalVacuumCyclotomicCompositeCofactor
import IPRADerivations.Analysis.Polynomials.RootFinding.Descent.Monic.GaussianMonicResidualRadius

/-! The actual Gaussian remainder in the composite coprimality step
is small at all unit-labelled phases of the current divisor. This
bound is uniform in the phase label and uses the stored quotient's
coefficient mass. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCompositeRemainder

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open CyclotomicCompositeDivides (dividesBinomial phiDivides)
open CyclotomicCompositeStage (stage)
open CyclotomicExactDivides (cyclotomicExact cyclotomicMonic exact_at_of subst_cyclotomicExact subst_cyclotomicMonic)
open CyclotomicProgramTable (cyclotomicList cyclotomicDegree subst_cyclotomicDegree)
open CyclotomicRowsConstantBridge (monic_list_length monic_list_lead)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (evaluate qmul qadd horner_canonical)
open GaussianRationalMetric (bounded qsub)
open GaussianRationalMonicReduction (reducedRemainder reducedQuotient reduction_evaluation)
open GaussianRationalPolynomialBuffers (zeros)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (canonicalCoefficients qsub_congr qadd_sub_cancel)
open TerminalVacuumCyclotomicCofactorCap (evaluationCap evaluation_bound)
open TerminalVacuumCyclotomicPowers (generator)
open TerminalVacuumCyclotomicResidualClock (productDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

local notation "outerQuotient" => TerminalVacuumCyclotomicCompositeCofactor.quotient
local notation "clock" => TerminalVacuumCyclotomicCompositeCofactor.clock

def remainder (k d : PTm n) :=
  reducedRemainder (cyclotomicMonic d) (outerQuotient k (succ d)) (cyclotomicDegree (succ d)) (succ (succ k))

def quotient (k d : PTm n) :=
  reducedQuotient (cyclotomicMonic d) (outerQuotient k (succ d)) (cyclotomicDegree (succ d)) (succ (succ k))

def cost (k d : PTm n) := productDenominator (succ d)+evaluationCap (quotient k d)

ipra_subst remainder [GaussianRationalMonicReduction.subst_reducedRemainder,subst_cyclotomicMonic,
  TerminalVacuumCyclotomicCompositeCofactor.subst_quotient,subst_cyclotomicDegree]
ipra_subst quotient [GaussianRationalMonicReduction.subst_reducedQuotient,subst_cyclotomicMonic,
  TerminalVacuumCyclotomicCompositeCofactor.subst_quotient,subst_cyclotomicDegree]

/-- The candidate is the exact stored remainder whose vanishing is
required in the composite division step. -/
theorem actual (k d : PTm n) : phiDivides (stage k (succ d)) (cyclotomicList (succ d)) k =
    (remainder k d ≐ zeros (cyclotomicDegree (succ d))) := rfl

theorem stored (k d : PTm n) : Γ ⊢[PRAAx] (length (remainder k d) ≐ cyclotomicDegree (succ d)) ⋏
    canonicalCoefficients (remainder k d) :=
  .andI (GaussianRationalMonicReduction.remainder_length _ _ _ _) (GaussianRationalMonicReduction.remainder_canonical _ _ _ _)

private theorem restrict_exact (j k : PTm n) (small : Γ ⊢[PRAAx] le j k) (h : Γ ⊢[PRAAx] cyclotomicExact k) :
    Γ ⊢[PRAAx] cyclotomicExact j := by
  unfold cyclotomicExact
  ipra_enter [hi] with [small,h] using [subst_cyclotomicExact]
  exact exact_at_of (Syn.shift k) (var 0) h (lt_of_lt_of_le hi small)

/-- The unmodified candidate remainder is cofinally small at every
unit-labelled phase of the current divisor, with one common clock. -/
theorem remainder_bound (k d p a t : PTm n)
    (unitAct : Γ ⊢[PRAAx] gcd (succ d) a ≐ one) (small : Γ ⊢[PRAAx] lt (succ d) (succ k))
    (divides : Γ ⊢[PRAAx] dvd (succ d) (succ k)) (hp : Γ ⊢[PRAAx] le (clock k (succ d) t) p)
    (hexact : Γ ⊢[PRAAx] cyclotomicExact k) (h : Γ ⊢[PRAAx] dividesBinomial (stage k (succ d)) k) :
    Γ ⊢[PRAAx] bounded (evaluate (remainder k d) (generator p (succ d) a)) (cost k d) (unit t) := by
  let D := succ d
  let z := generator p D a
  let F := cyclotomicMonic d
  let Q := outerQuotient k D
  let L := cyclotomicDegree D
  let T := qmul (evaluate F z) (evaluate (quotient k d) z)
  let R := evaluate (remainder k d) z
  have hD : Γ ⊢[PRAAx] le one D := Common.one_le_succ d
  have hL := CyclotomicCompositeValues.phi_degree_positive D hD
  have epsilon := unit_positive (Γ := Γ) t
  have before : Γ ⊢[PRAAx] le D k := (succ_monus_succ _ _).eqSymm.eqTrans small
  have lowerExact := restrict_exact D k before hexact
  have vanishes : Γ ⊢[PRAAx] bounded (evaluate F z) one (unit t) :=
    TerminalVacuumCyclotomicNativeResidual.residual d p a t unitAct (le_trans (le_add_right _ _) hp) lowerExact
  have qBound := TerminalVacuumCyclotomicCompositeCofactor.quotient_bound k D p a t hD (le_of_lt small)
    unitAct divides hp hexact h
  have tBound : Γ ⊢[PRAAx] bounded T (evaluationCap (quotient k d)) (unit t) :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _) (bounded_product_one_right epsilon vanishes
      (evaluation_bound (quotient k d) p D a hD))
  have read : Γ ⊢[PRAAx] evaluate Q z ≐ qadd T R :=
    reduction_evaluation F Q L (succ (succ k)) z hL (monic_list_length _ _) (monic_list_lead _ _)
      (TerminalVacuumCyclotomicCompositeCofactor.quotient_length k D)
  have cancel := (qsub_congr read (.eqRefl T)).eqTrans (qadd_sub_cancel T R (horner_canonical _ _ _))
  exact bound_congr cancel (.eqRefl _) (.eqRefl _)
    (GaussianMonicResidualRadius.bounded_difference_same_den _ _ _ _ _ epsilon qBound tBound)

#print axioms stored
#print axioms remainder_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumCyclotomicCompositeRemainder
