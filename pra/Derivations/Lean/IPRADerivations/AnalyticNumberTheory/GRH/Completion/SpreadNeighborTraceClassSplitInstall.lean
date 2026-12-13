import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitMaps
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitRows

/-! Install the complement chart in the actual compiler. Selection of the old representative uses the class program and counts, which do not depend on the chart stored here. -/

set_option autoImplicit false
set_option maxHeartbeats 225000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open SpreadNeighborTraceFamily (Family)
open SpreadNeighborRankWeights (Program)
open SpreadNeighborRankWeights.Program (integralChart)
open SpreadNeighborCyclotomic (conductorLattice)
open SpreadNeighborSeries.Family.Regular (Structure)
open SpreadNeighborCoefficientCount (nativePayment)
open SpreadNeighborTraceReduction (level traceRows level_guards ordinary_lower)
open FinalLevelPlaceCount (fullCount)
open Totient (phi)
variable (A : Program) (Y : Family) (X : PTm 1) (H : PTm 2) (R P seed : PTm 1) (F G : PTm 2)

def program :=
  let Z := conductorLattice Y (level X)
  (A.marked Z).compiledProgram Z R P seed F G

def install : Program :=
  let B := equippedChart Y (level X) (program A Y X R P seed F G) H seed
  {A with base := {A.base with basis := B}}

theorem chart_installed :
    let J := program (install A Y X H R P seed F G) Y X R P seed F G
    J.base.basis = integralChart (equippedChart Y (level X) J H seed) Y.split Y.size := by
  intro J
  rfl

theorem stage_maps (E : PTm 1) (i x : PTm n) :
    let J := program (install A Y X H R P seed F G) Y X R P seed F G
    let p := inst1 Y.split (pairT i x)
    (Γ ⊢[PRAAx] le one i) →
    (Γ ⊢[PRAAx] inst1 Y.places x ≐ fullCount (num 18480) (inst1 X x)) →
    (Γ ⊢[PRAAx] Primes.prime p) →
    (Γ ⊢[PRAAx] rem p (progression (inst1 (level X) x)) ≐ one) →
    (Γ ⊢[PRAAx] reducedMaps Y (level X) J H seed F G E i x) →
    (Γ ⊢[PRAAx] J.localMaps (conductorLattice Y (level X)).measured seed F G E i x) := by
  intro J p hi count hp ap u
  ipra_obtain ⟨positive,base,size⟩ := level_guards (Γ := Γ) X x
  exact maps Y (level X) J H seed F G E i x (chart_installed A Y X H R P seed F G)
    hi (count.eqTrans size) hp (ordinary_lower positive base).andE₁ ap u

#print axioms stage_maps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
