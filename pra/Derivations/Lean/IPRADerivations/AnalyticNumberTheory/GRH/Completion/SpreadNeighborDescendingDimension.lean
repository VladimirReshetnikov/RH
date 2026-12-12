import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDimension
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborDescendingCharts

/-! A one-sided dimension comparison for a downward-closed family.

The upper rank needs enough representatives for the target
dimension to be at most the weighted degree bound. For an argument
that bounds it by summing over every target class, this is the
endpoint where coverage of all those classes is needed. The lower
rank needs a lower bound on the source dimension from its retained
classes. It does not need to exhaust the possible source classes.

The finite list sizes below the upper rank are computed. The input
still has to store admissible trace data in all slots and provide
the compatible marked charts into the indicated complements.
Unused slots may repeat candidates. The weighted square-shell
lower counts are a separate hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 370000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem dimension_of_descent (A : Program) (seed split : PTm 1)
    (G d L b q r N k f ρ w u H P Q B C x D W a : PTm n)
    (arith : Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q)
    (hd : Γ ⊢[PRAAx] le one D)
    (clock : Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ)))
    (h : Γ ⊢[PRAAx] (A.sized seed).frames x)
    (ht : Γ ⊢[PRAAx] inst1 A.height x ≐ succ (k+(two*ρ+one)))
    (ha : Γ ⊢[PRAAx] le one (inst1 seed x))
    (v : Γ ⊢[PRAAx] (A.descend seed).descent split x D f a k (two*ρ+one))
    (card : Γ ⊢[PRAAx] cardinalities G d L k N f ρ B C ((A.descend seed).initial k x)
      ((A.descend seed).targetSize b w H u k f ρ x) ((A.descend seed).clearing k x)) :
    let F := A.descend seed
    let S := factorials k f ρ
    Γ ⊢[PRAAx] dimensions G d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (F.initial k x*S) (F.targetSize b w H u k f ρ x) (F.clearing k x*S) := by
  have hi : Γ ⊢[PRAAx] lt (k+(two*ρ+one)) (inst1 A.height x) :=
    le_congr (.eqRefl _) ht.eqSymm (le_refl _)
  have z := le_congr (.eqRefl _) (top_count A seed _ x ht).eqSymm ha
  exact dimension (A.descend seed) split G d L b q r N k f ρ w u H P Q B C x D W a
    arith hd clock h hi z (candidates_of_descent h hi v) card

#print axioms dimension_of_descent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
