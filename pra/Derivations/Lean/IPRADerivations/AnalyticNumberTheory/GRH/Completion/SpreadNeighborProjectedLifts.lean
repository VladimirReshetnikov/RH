import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLineTransfer
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborProjection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLiftMatrix

/-! Test the local lines of the trace-dual lift on the cleared
inverse itself. The two readers use U.second and U.first in that
order because the split trace form exchanges the two halves.
The data tested by the row congruences do not use the lift. -/

set_option autoImplicit false
set_option maxHeartbeats 165000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborProjectedLifts

open_ipra
open SpreadNeighborIntegralBasis (Basis shape subst_shape coordinate coordinate_at)
open SpreadNeighborIntegral (column subst_column)
open SpreadNeighborLineTransfer (same equivalent)
open SpreadNeighborLineMembership (line)
open SpreadNeighborNormalize (two_square)
open SpreadNeighborTraceInverse (matrix)
open SpreadNeighborSplitInverse (right subst_right component_at)
open SpreadNeighborDualBasis (lifted subst_lifted)
open SpreadNeighborLiftMatrix (lift column_lift)
open SpreadNeighborProjection (row evaluate exchange_rows)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {B U : Basis} {Q V A : PTm 2} {N D y X R j p i x t l : PTm n}

theorem value (a l : PTm n) (hD : Γ ⊢[PRAAx] le one D) (hb : Γ ⊢[PRAAx] shape B N D y)
    (r : Γ ⊢[PRAAx] row Q V A N D y (pairT a (pairT l y)))
    (c : Γ ⊢[PRAAx] lifted V N D y X R j) :
    Γ ⊢[PRAAx] rem (inst2 (coordinate B Q) a (pairT l (column R y j))) D ≐
      rem (inst2 (coordinate B A) a (pairT l (column X y j))) D :=
  (congrAp2 remF (coordinate_at B Q _ _ _ _ _ _ _ hb) (.eqRefl _)).eqTrans
    ((evaluate Q V A _ _ _ _ _ _ _ hD r c).eqTrans
      (congrAp2 remF (coordinate_at B A _ _ _ _ _ _ _ hb).eqSymm (.eqRefl _)))

theorem rows_agree (F : PTm 1) (hp : Γ ⊢[PRAAx] le two p)
    (hl : Γ ⊢[PRAAx] lt l (inst1 F x)) :
    let y := pairT t (pairT (succ i) x)
    let z := pairT l (column R y j)
    let w := pairT l (column X y j)
    (Γ ⊢[PRAAx] shape B N (p*p) y) →
    (Γ ⊢[PRAAx] right B U i (inst1 F x) N (p*p) y) →
    (Γ ⊢[PRAAx] lifted (matrix U F) N (p*p) y X R j) →
    (Γ ⊢[PRAAx] same (coordinate B B.first) (coordinate B U.second) p i z w ⋏
      same (coordinate B B.second) (coordinate B U.first) p i z w) := by
  intro y z w hb g c
  dsimp only [z,w,y] at hb g c ⊢
  have hD := le_trans Common.one_le_two (two_square hp)
  refine .andI ?_ ?_
  all_goals
    ipra_enter [ha] with [hD,hl,hb,g,c] using [subst_shape,subst_right,subst_lifted,
      subst_inst1,subst_column]
    have r := exchange_rows B U F _ _ _ _ _ _ _ hD hl ha (component_at g hl ha)
  · exact value _ _ hD hb r.andE₁ c
  · exact value _ _ hD hb r.andE₂ c

theorem line_iff (H : SpreadNeighborBasisChange.Basis) (B U : Basis) (F : PTm 1)
    (N p i x t X j l z : PTm n) (hp : Γ ⊢[PRAAx] Primes.prime p)
    (hj : Γ ⊢[PRAAx] lt j N) (hl : Γ ⊢[PRAAx] lt l (inst1 F x)) :
    let y := pairT t (pairT (succ i) x)
    let R := lift (matrix U F) N (p*p) y X
    let L := line H (coordinate B B.first) (coordinate B B.second) p i z (pairT l (column R y j))
    let P := line H (coordinate B U.second) (coordinate B U.first) p i z (pairT l (column X y j))
    (Γ ⊢[PRAAx] shape B N (p*p) y) →
    (Γ ⊢[PRAAx] right B U i (inst1 F x) N (p*p) y) →
    (Γ ⊢[PRAAx] (L ⟶ P) ⋏ (P ⟶ L)) := by
  intro y R L P hb g
  have h := rows_agree F hp.andE₁ hl hb g (column_lift (matrix U F) (p*p) y X hj)
  exact equivalent H z hp h.andE₁ h.andE₂

#print axioms line_iff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborProjectedLifts
