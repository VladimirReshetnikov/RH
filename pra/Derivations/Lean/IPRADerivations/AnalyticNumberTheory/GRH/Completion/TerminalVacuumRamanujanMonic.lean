import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumRamanujanPolynomialEvaluation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicExactness

/-! The native monic remainder of the signed trace polynomial has
the same cofinal evaluations as the conductor-scaled source polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanMonic

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootSeparation (separationPrecision)
open CyclotomicExactDivides (cyclotomicMonic subst_cyclotomicMonic)
open CyclotomicProgramTable (cyclotomicDegree subst_cyclotomicDegree)
open CyclotomicRowsConstantBridge (monic_list_length monic_list_lead)
open GaussianCoefficientL1 (subCoefficients subst_subCoefficients)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_symmetric distance_triangle_same)
open GaussianRationalHorner (evaluate qmul qadd qmul_canonical)
open GaussianReciprocalHorner (qadd_commutative)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalMonicCompanion (difference_evaluation sub_length)
open GaussianRationalMonicReduction (reducedQuotient reducedRemainder subst_reducedQuotient subst_reducedRemainder
  remainder_length reduction_evaluation)
open GaussianRationalReciprocal (bound_congr bounded_product_one_right)
open GaussianRationalSyntheticDivision (qsub_congr qadd_sub_cancel)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalVacuumCyclotomicCofactorCap (evaluationCap evaluation_bound)
open TerminalVacuumCyclotomicPowers (generator)
open TerminalVacuumRamanujanPolynomial (tracePolynomial subst_tracePolynomial polynomial_length)
open TerminalVacuumRamanujanPolynomialEvaluation (scaledPolynomial subst_scaledPolynomial scaled_length
  observationClock evaluations_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def remainder (f : PTm 2) (k N x : PTm n) :=
  let P := succ k
  reducedRemainder (cyclotomicMonic k) (tracePolynomial f P (succ N) x) (cyclotomicDegree P) (pred P)

def quotient (f : PTm 2) (k N x : PTm n) :=
  let P := succ k
  reducedQuotient (cyclotomicMonic k) (tracePolynomial f P (succ N) x) (cyclotomicDegree P) (pred P)

def difference (f : PTm 2) (k N x : PTm n) :=
  subCoefficients (remainder f k N x) (scaledPolynomial f (succ k) N x) (cyclotomicDegree (succ k))

def cost (f : PTm 2) (k N x : PTm n) :=
  evaluationCap (quotient f k N x)+TerminalVacuumRamanujanPolynomialEvaluation.cost f (succ k) N x

def clock (P N t : PTm n) := TerminalVacuumCyclotomicResidualClock.clock P t+observationClock P N t

ipra_subst remainder [subst_reducedRemainder,subst_cyclotomicMonic,subst_tracePolynomial,subst_cyclotomicDegree,PTm.subst_pred]
ipra_subst quotient [subst_reducedQuotient,subst_cyclotomicMonic,subst_tracePolynomial,subst_cyclotomicDegree,PTm.subst_pred]
ipra_subst difference [subst_subCoefficients,subst_remainder,subst_scaledPolynomial,subst_cyclotomicDegree]

theorem difference_length (f : PTm 2) (k N x : PTm n) :
    Γ ⊢[PRAAx] length (difference f k N x) ≐ cyclotomicDegree (succ k) := sub_length _ _ _

theorem trace_length (f : PTm 2) (k N x : PTm n) :
    Γ ⊢[PRAAx] length (tracePolynomial f (succ k) (succ N) x) ≐ succ (pred (succ k)) :=
  polynomial_length _ _ _

theorem remainder_at (f : PTm 2) (k N x p A t : PTm n)
    (hA : Γ ⊢[PRAAx] lt A (succ k))
    (cop : Γ ⊢[PRAAx] gcd (succ A) (succ k) ≐ one)
    (sep : Γ ⊢[PRAAx] le (separationPrecision (succ k)) t)
    (late : Γ ⊢[PRAAx] le (clock (succ k) N t) p) :
    let z := generator p (succ k) (succ A)
    Γ ⊢[PRAAx] distanceBounded (evaluate (remainder f k N x) z)
      (evaluate (scaledPolynomial f (succ k) N x) z) (cost f k N x) (unit t) := by
  intro z
  let P := succ k
  let a := succ A
  let F := cyclotomicMonic k
  let T := tracePolynomial f P (succ N) x
  let R := remainder f k N x
  let Q := quotient f k N x
  let U := qmul (evaluate F z) (evaluate Q z)
  have hP : Γ ⊢[PRAAx] le one P := Common.one_le_succ k
  have hD := unit_positive (Γ := Γ) t
  have degree := CyclotomicCompositeValues.phi_degree_positive P hP
  have unitAct := DiophantineNumberTheory.Coprime.gcd_comm_one (Common.pos_of_one_le hP) cop
  have vanish : Γ ⊢[PRAAx] bounded (evaluate F z) one (unit t) :=
    TerminalVacuumCyclotomicNativeResidual.residual k p a t unitAct (le_trans (le_add_right _ _) late)
      (TerminalVacuumCyclotomicExactness.exact_through P)
  have product : Γ ⊢[PRAAx] bounded U (evaluationCap Q) (unit t) :=
    bound_congr (.eqRefl _) (one_mul _) (.eqRefl _)
      (bounded_product_one_right hD vanish (evaluation_bound Q p P a hP))
  have read : Γ ⊢[PRAAx] evaluate T z ≐ qadd U (evaluate R z) :=
    reduction_evaluation F T (cyclotomicDegree P) (pred P) z degree (monic_list_length _ _)
      (monic_list_lead _ _) (trace_length f k N x)
  have distance : Γ ⊢[PRAAx] distanceBounded (evaluate T z) (evaluate R z) (evaluationCap Q) (unit t) := by
    change Γ ⊢[PRAAx] bounded (qsub (evaluate T z) (evaluate R z)) (evaluationCap Q) (unit t)
    have flipped := read.eqTrans (qadd_commutative U (evaluate R z))
    have cancel := (qsub_congr flipped (.eqRefl _)).eqTrans
      (qadd_sub_cancel (evaluate R z) U (qmul_canonical _ _))
    exact bound_congr cancel.eqSymm (.eqRefl _) (.eqRefl _) product
  have close := evaluations_at f P N x p A t hP hA cop sep (le_trans (le_add_left _ _) late)
  exact distance_triangle_same _ _ _ _ _ _ hD (distance_symmetric _ _ _ _ hD distance) close

theorem difference_at (f : PTm 2) (k N x p A t : PTm n)
    (width : Γ ⊢[PRAAx] succ N ≐ cyclotomicDegree (succ k))
    (hA : Γ ⊢[PRAAx] lt A (succ k)) (cop : Γ ⊢[PRAAx] gcd (succ A) (succ k) ≐ one)
    (sep : Γ ⊢[PRAAx] le (separationPrecision (succ k)) t)
    (late : Γ ⊢[PRAAx] le (clock (succ k) N t) p) :
    Γ ⊢[PRAAx] bounded (evaluate (difference f k N x) (generator p (succ k) (succ A))) (cost f k N x) (unit t) := by
  have read := difference_evaluation (remainder f k N x) (scaledPolynomial f (succ k) N x)
    (cyclotomicDegree (succ k)) (generator p (succ k) (succ A)) (remainder_length _ _ _ _)
    ((scaled_length f (succ k) N x).eqTrans width)
  exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (remainder_at f k N x p A t hA cop sep late)

#print axioms remainder_at
#print axioms difference_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumRamanujanMonic
