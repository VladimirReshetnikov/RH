import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorCenterCutoff
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics

/-! The original scheduled principal values at the common Taylor
center satisfy a dyadic changed-level Euler estimate across a fresh prime.
The two original cutoffs can differ. -/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenterEuler

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalHorner (qzero qmul qadd)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalSyntheticDivision (qone)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalDistanceOrder (distance_symmetric)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianNameArithmetic (sum_difference)
open PrincipalTaylorCenterMultiples (reciprocalPower aligned_prime_head)
open PrincipalTaylorCenterCutoff (regularizedHead scheduled_cutoff_distance)
open PrincipalTaylorCoefficientProgram (cutoff)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (coefficientPrecisionFor)
open GeneratedVertexNormSamples (principalValue)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def factor (p a : PTm n) : PTm n := qsub qone (reciprocalPower p a)

ipra_subst factor [PrincipalTaylorCenterMultiples.subst_reciprocalPower]

private theorem aligned_regularized (q p a L : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime p)
    (hnew : Γ ⊢[PRAAx] neg (dvd p q)) :
    Γ ⊢[PRAAx] regularizedHead (p*L) q a ≐
      qadd (regularizedHead (p*L) (q*p) a) (qmul (reciprocalPower p a) (regularizedHead L q a)) := by
  ipra_gauss_eq with [aligned_prime_head q p a L hq hp hnew]

private theorem reciprocal_unit (p a : PTm n) (hp : Γ ⊢[PRAAx] le one p) :
    Γ ⊢[PRAAx] bounded (reciprocalPower p a) one one := by
  ipra_gauss_bound

/-- Transport the two literal principal schedule samples across a fresh
prime at a common Taylor center. Either stage may be the later one. -/
theorem scheduled_prime_error (q p J k l r : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hp : Γ ⊢[PRAAx] prime p)
    (hnew : Γ ⊢[PRAAx] neg (dvd p q))
    (hk : Γ ⊢[PRAAx] le r (coefficientPrecisionFor q J k))
    (hl : Γ ⊢[PRAAx] le r (coefficientPrecisionFor (q*p) J l)) :
    Γ ⊢[PRAAx] distanceBounded (principalValue (q*p) J l qzero)
      (qmul (factor p (anchor J)) (principalValue q J k qzero)) (num 3) (unit (succ r)) := by
  let a := anchor J
  let C := cutoff J (coefficientPrecisionFor q J k)
  let D := cutoff J (coefficientPrecisionFor (q*p) J l)
  let L := C+D
  let N := p*L
  let X := principalValue q J k qzero
  let Y := principalValue (q*p) J l qzero
  let F := reciprocalPower p a
  let B := unit (succ r)
  have hB : Γ ⊢[PRAAx] le one B := unit_positive _
  have hCL : Γ ⊢[PRAAx] le C L := le_add_right _ _
  have hDL : Γ ⊢[PRAAx] le D L := le_add_left _ _
  have hp1 := Common.one_le_of_pos (prime_eq_succ_pred hp)
  have hLN : Γ ⊢[PRAAx] le L N := le_congr (one_mul L) (.eqRefl _) (mul_le_mul_right L hp1)
  have dx := scheduled_cutoff_distance q J k N r (le_trans hCL hLN) hk
  have dy := scheduled_cutoff_distance (q*p) J l N r (le_trans hDL hLN) hl
  have du := scheduled_cutoff_distance q J k L r hCL hk
  have dmul := distance_mul_left_one hB (reciprocal_unit p a hp1) du
  have parallel : Γ ⊢[PRAAx]
      distanceBounded (qadd (regularizedHead N (q*p) a) (qmul F (regularizedHead L q a)))
        (qadd Y (qmul F X)) (one+one) B :=
    bound_congr (sum_difference _ _ _ _).eqSymm
      (congrAdd (.eqRefl _) (one_mul one)) (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ hB dy dmul)
  have hbal : Γ ⊢[PRAAx] qsub (qadd Y (qmul F X)) X ≐ qsub Y (qmul (factor p a) X) := by
    ipra_gauss_eq
  have bal : Γ ⊢[PRAAx] distanceBounded (qadd Y (qmul F X)) X (num 3) B := by
    ipra_metric_chain [distance_symmetric _ _ _ _ hB parallel, dx]
      with [aligned_regularized q p a L hq hp hnew]
  exact bound_congr hbal (.eqRefl _) (.eqRefl _) bal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalTaylorCenterEuler
