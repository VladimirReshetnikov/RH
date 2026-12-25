import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.HalfTrace

/-! For conductor at least three, twice the projected first half
approximates the signed arithmetic trace at the original precision. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open Totient (phi)
open GRH.CharacterRootConjugateComplement (conjugateBudget)
open GRH.CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GRH.TerminalVacuumCyclotomicCompactTrace (compactBody power_trace_eq)
open GRH.TerminalVacuumRamanujanMobius (data)
open GRH.TerminalVacuumRamanujanSchedule (phase errorBits)
open GRH.TerminalVacuumRamanujanTrace (observed_at)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialRealPart (projection)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianRationalFiniteSum (sum)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalNaturalScale (natScale naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def halfDegree (P : PTm n) := ap2 (sumF Totatives.evB) P P

ipra_subst halfDegree

theorem half_degree {P : PTm n} (hP : Γ ⊢[PRAAx] le (succ two) P) :
    Γ ⊢[PRAAx] phi P ≐ halfDegree P + halfDegree P :=
  (Totatives.phi_even_at hP).eqTrans (by unfold halfDegree; ipra_ring)

theorem real_trace (p P k t : PTm n) (hP : Γ ⊢[PRAAx] le (succ two) P)
    (hp : Γ ⊢[PRAAx] le (phase P t) p) :
    Γ ⊢[PRAAx] distanceBounded
      (natScale two (projection (sum compactBody (halfDegree P) (data p P k))))
      (qsub (naturalPoint (part true P k)) (naturalPoint (part false P k)))
      (halfDegree P * conjugateBudget + one) (unit t) := by
  have twoP := le_trans (le_succ_self two) hP
  have pos := le_trans Common.one_le_two twoP
  have time : Γ ⊢[PRAAx] le t (errorBits P t) :=
    le_trans (le_add_right _ _) (le_add_right _ _)
  have late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p :=
    le_trans (add_le_add_right (num 526) time) hp
  exact distance_triangle_same _ _ _ _ _ _ (unit_positive t)
    (half_trace p k t twoP (half_degree hP) late)
    (distance_congr (power_trace_eq p P k pos).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (observed_at p P k t pos hp))

#print axioms subst_halfDegree
#print axioms half_degree
#print axioms real_trace

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
