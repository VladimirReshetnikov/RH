import IPRADerivations.Analysis.Trigonometry.Cyclic.ExponentialRoots.RootOffset
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumCyclotomicCompactTrace

/-! Specialize the cyclic difference estimate to a primitive embedding. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic

open_ipra
open LeanProofs.IPRA.Analysis
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalConjugation (point)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (distanceBounded)
open TerminalVacuumCyclotomicCompactTrace (compactTerm)
open ReducedResidues (label)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q : PTm n}

theorem sampled_pair (i j r t : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (late : Γ ⊢[PRAAx] le (phasePrecisionFloor t) p) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (point (compactTerm p q j r)) (compactTerm p q i r))
      (compactTerm p q (offset q i j) r) pairCost (unit t) :=
  sampled_offset i j (label q r) t hq late

#print axioms sampled_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborCyclotomic
