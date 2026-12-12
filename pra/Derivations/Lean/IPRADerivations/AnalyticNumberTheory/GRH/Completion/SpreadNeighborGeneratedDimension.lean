import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFamilyBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborFamilyFrames

/-! Use generated trace forms directly at compact representatives.
The checks on the two basis changes only read the triangular
factors and the intermediate products. The frames require the
metric bounds but no separate normalization test. -/

set_option autoImplicit false
set_option maxHeartbeats 170000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open SpreadNeighborTraceFamily (Family)
open SpreadMassClocks (top bottom clocks)
open SpreadLinkRatio (lifts dimensions)
open SpreadLinkFilling (bessel)
open SpreadLinkConditions (tests)
open SpreadNeighborAtlas (owner)
open SpreadNeighborFiniteAtlas (Tables)
open SpreadNeighborIsometries (Matrices)
open SpreadNeighborIntegral (integral)
open SpreadNeighborIntegralBasis (coordinate)
open SpreadNeighborGeneratorRows (onColumns)
open SpreadNeighborTraceProducts (agrees)
open SpreadNeighborBasisVolume (chain)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem generated_mark (A : Program) (Z : Family) (T : Tables) (W : Matrices) (p i d x : PTm n) :
  let z := pairT i x
  let y := pairT (succ i) x
  let N := inst1 Z.size y
  let u := pairT (inst2 T.complement d y) y
  let X := inst2 W.map d y
  let f := inst1 Z.places x
  let j := SpreadNeighborAtlas.owner d
  (Γ ⊢[PRAAx] integral X N) →
  (Γ ⊢[PRAAx] onColumns T.change (coordinate T.basis T.basis.first) (coordinate T.basis T.basis.second)
    p i f N (pairT d y) u X) →
  (Γ ⊢[PRAAx] agrees T.basis (inst2 T.forms zero (pairT one u)) N (p*p) i f u) →
  (Γ ⊢[PRAAx] integral (inst2 (A.ordinaryTable Z.generated) j y) N) →
  (Γ ⊢[PRAAx] chain (inst2 Z.bases (A.reprAt (A.destination d y) z) z) (inst1 Z.size z)) →
  (Γ ⊢[PRAAx] chain (inst2 Z.bases (A.reprAt j y) y) N) →
  (Γ ⊢[PRAAx] A.familyMark Z.generated T W p i d x) := by
  intro z y N u X f j hx cols g hs old now
  exact .andI hx (.andI cols (.andI g (.andI hs
    (.andI (Z.basis_at A (A.destination d y) i x old) (Z.basis_at A j (succ i) x now)))))

theorem dimension_of_generated (A : Program) (Z : Family) (seed : PTm 1)
    (F G : PTm 2) (E : PTm 1) (R d L b q r N k ρ w u H P Q B C x D W a : PTm n) :
    let f := inst1 Z.places x
    let J := A.installedFamily Z.generated seed F G
    let T := (J.installTurns seed F G E).descend seed
    let S := factorials k f ρ
    (Γ ⊢[PRAAx] tests b q r N k f ρ w u H P Q) →
    (Γ ⊢[PRAAx] le one D) →
    (Γ ⊢[PRAAx] clocks P Q (top D f W a) (bottom W a) (f*(k+lifts ρ))) →
    (Γ ⊢[PRAAx] (J.sized seed).metrics x) →
    (Γ ⊢[PRAAx] inst1 J.height x ≐ succ (k+(two*ρ+one))) →
    (Γ ⊢[PRAAx] le one (inst1 seed x)) →
    (Γ ⊢[PRAAx] J.familyDescent Z.generated seed F G E x D a k (two*ρ+one)) →
    (Γ ⊢[PRAAx] cardinalities R d L k N f ρ B C (T.initial k x)
      (T.targetSize b w H u k f ρ x) (T.clearing k x)) →
    (Γ ⊢[PRAAx] dimensions R d L (bessel q r k f ρ B) b (q*r) N k f ρ B C
      (T.initial k x*S) (T.targetSize b w H u k f ρ x) (T.clearing k x*S)) := by
  intro f J T S arith hd clock h ht ha v card
  exact dimension_of_family A Z.generated seed F G E R d L b q r N k ρ w u H P Q B C x D W a
    arith hd clock (frames_of_metrics (J.sized seed) Z.generated x h) ht ha v card

#print axioms generated_mark
#print axioms dimension_of_generated

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
