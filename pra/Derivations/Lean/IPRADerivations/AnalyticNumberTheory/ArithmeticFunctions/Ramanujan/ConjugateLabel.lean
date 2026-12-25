import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Ramanujan.ConjugateSample
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.ReducedResidueReflection

/-! In the increasing list of primitive labels, the conjugate occurs at the reversed index. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan

open_ipra
open LeanProofs.IPRA.Analysis
open Totient (phi)
open ReducedResidues (below label label_reflection)
open GRH.TerminalVacuumCyclotomicCompactTrace (compactTerm powerSample subst_powerSample)
open GRH.CharacterRootConjugateComplement (conjugateBudget)
open GRH.CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalConjugation (point)
open GaussianRationalDistanceOrder (distance_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem conjugate_label (p k t : PTm n) {P i : PTm n}
    (hP : Γ ⊢[PRAAx] le two P) (hi : Γ ⊢[PRAAx] lt i (phi P))
    (hp : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded (compactTerm p P k (monus (phi P) (succ i)))
      (point (compactTerm p P k i)) conjugateBudget (unit t) := by
  have addr : Γ ⊢[PRAAx] compactTerm p P k (monus (phi P) (succ i)) ≐
      powerSample p P k (monus P (label P i)) := by
    unfold compactTerm
    ipra_rw [label_reflection hP hi] using [subst_powerSample]
  exact distance_congr addr.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (power_sample_conjugate p k t hP (below P i hi) hp)

#print axioms conjugate_label

end LeanProofs.IPRA.AnalyticNumberTheory.Ramanujan
