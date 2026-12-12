import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborLayoutDeterminant

/-! The marked complement determinant can be replaced by a rank
recurrence. It uses only the old compact representative's stored
form, the scale of the split and the last summand at the raw slot.
No determinant from the chosen orientation occurs in this recurrence. -/

set_option autoImplicit false
set_option maxHeartbeats 190000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianScalarDeterminant (scalarDet subst_scalarDet)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalFiniteProduct (qprod)
open SpreadNeighborBlockDeterminant (trailing layout_det)
open SpreadNeighborIsometries (Matrices)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def splitVolume (B : Program) (s d z y : PTm n) :=
  let M := inst1 B.base.size z
  let N := inst1 B.base.size y
  let r := pairT (B.destination d y) z
  let u := pairT (B.slot d y) y
  qmul (qmul (qprod (var 1) M s) (scalarDet (inst2 B.forms zero (pairT zero r)) M))
    (trailing (inst2 B.base.forms zero (pairT one u)) M N)

theorem marked_volume (B : Program) (U : Matrices) (F G : PTm 2) (E : PTm 1)
    (s d i x : PTm n) :
    let z := pairT i x
    let y := pairT (succ i) x
    let N := inst1 B.base.size y
    (Γ ⊢[PRAAx] lt zero (inst1 B.params.forms y)) →
    (Γ ⊢[PRAAx] le (inst1 B.base.size z) N) →
    (Γ ⊢[PRAAx] B.rawSplit U F G E s d z y) →
    (Γ ⊢[PRAAx] scalarDet (inst2 B.forms zero (pairT one (pairT (B.destination d y) y))) N ≐
      B.splitVolume s d z y) := by
  intro z y N l h r
  unfold splitVolume
  dsimp only [y,z,N]
  ipra_rw [split_at,previous_at,ambient_at] using [subst_scalarDet,subst_qmul,subst_reprAt]
  exact layout_det l h r.andE₁

#print axioms marked_volume

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
