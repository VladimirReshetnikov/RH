import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ConjugateBlock
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameArithmetic
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialRealPart

/-! A conjugate pair contributes twice its real part. Only the second
block needs a sampling error when we make this replacement. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open Totient (phi)
open GRH.CharacterRootConjugateComplement (conjugateBudget)
open GRH.CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GRH.TerminalVacuumCyclotomicCompactTrace (compactBody powerTrace)
open GRH.TerminalVacuumRamanujanMobius (data)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialRealPart (projection conjugate_sum)
open GaussianNameArithmetic (sum_difference_cancel_left)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalFiniteSum (sum)
open GaussianRationalHorner (qadd)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalReciprocal (bound_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem half_trace (p k t : PTm n) {P q : PTm n}
    (hP : Γ ⊢[PRAAx] le two P) (size : Γ ⊢[PRAAx] phi P ≐ q+q)
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded
      (natScale two (projection (sum compactBody q (data p P k))))
      (powerTrace p P k) (q*conjugateBudget) (unit t) := by
  let x := data p P k
  let a := sum compactBody q x
  let b := sum (offB compactBody) q (pairT q x)
  have split : Γ ⊢[PRAAx] powerTrace p P k ≐ qadd a b :=
    QSumTactics.qsum_split_of_eq compactBody size
  refine distance_symmetric _ _ _ _ (unit_positive t)
    (distance_congr split.eqSymm (conjugate_sum a) (.eqRefl _) (.eqRefl _) ?_)
  exact bound_congr (sum_difference_cancel_left a b (point a)).eqSymm (.eqRefl _) (.eqRefl _)
    (conjugate_block p k t hP size hp)

#print axioms half_trace

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
