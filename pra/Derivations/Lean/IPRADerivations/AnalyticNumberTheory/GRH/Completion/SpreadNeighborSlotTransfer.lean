import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSlotRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSplitForm

/-! A raw marked split into its assigned slot can be redirected to
the compact representative. The representative maps and both
paddings are computed. The hypotheses on the split forms check
only the old and new coordinates and their common scale.

This supplies the inverse and trace identities before orientation.
The mark, the reference basis, the oriented local congruence tests
and the lower square-shell count are separate requirements. -/

set_option autoImplicit false
set_option maxHeartbeats 270000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap)
open SpreadNeighborLattice (inverse preserves subst_preserves)
open SpreadNeighborSplitForm (layout)
open SpreadNeighborPadding (pad)
open SpreadNeighborAtlas (live owner)
open SpreadMatrixTrace (subst_same)
open SpreadNeighborTraceForm (subst_pull)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A : Program} {seed : PTm 1} {d x i j t F G s L N : PTm n}

theorem compact_preserves (A : Program)
    (h : Γ ⊢[PRAAx] preserves A.base.forms L N
      (pairT zero (pairT (A.reprAt t (pairT (succ i) x)) (pairT (succ i) x)))
      (pairT one (pairT (A.reprAt j (pairT i x)) (pairT (succ i) x))) F) :
    Γ ⊢[PRAAx] preserves A.forms L N (pairT zero (pairT t (pairT (succ i) x)))
      (pairT one (pairT j (pairT (succ i) x))) F := by
  ipra_enter [hi] using [subst_same,subst_pull]
  ipra_rw [ambient_at,split_at,previous_at] using [subst_same,subst_pull,subst_reprAt]
  simpa only [Syn.shift,subst_pairT,subst_reprAt,PTm.subst_succ,PTm.subst_zero,one]
    using h.allOpen.wk.impE hi

theorem slot_transfer (ht : Γ ⊢[PRAAx] lt (succ i) (inst1 A.height x))
    (g : Γ ⊢[PRAAx] (A.sized seed).level (pairT i x))
    (h : Γ ⊢[PRAAx] live (A.descend seed).install.atlas.atlas d (pairT (succ i) x)) :
    let y := pairT (succ i) x
    let z := pairT i x
    let B := A.sized seed
    let C := (A.descend seed).install
    let j := inst2 C.base.complement d y
    let r := B.reprAt j z
    let u := B.slot d y
    let L := inst1 A.params.forms y
    let M := inst1 A.base.size z
    let N := inst1 A.base.size y
    let X := B.representativeMap z r u
    let Y := B.inverseMap z r u
    let F' := rightMap (pad Y M N) F N N N
    let G' := rightMap G (pad X M N) N N N
    (Γ ⊢[PRAAx] inst1 A.params.forms z ≐ L) →
    (Γ ⊢[PRAAx] le M N) →
    (Γ ⊢[PRAAx] layout A.base.forms L M N (pairT u z) (pairT r z) (pairT u y) (pairT r y) s) →
    (Γ ⊢[PRAAx] inverse F G N) →
    (Γ ⊢[PRAAx] preserves A.base.forms L N
      (pairT zero (pairT (B.reprAt (owner d) y) y)) (pairT one (pairT u y)) F) →
    (Γ ⊢[PRAAx] inverse F' G' N ⋏
      preserves C.base.forms L N (pairT zero (pairT (owner d) y)) (pairT one (pairT j y)) F') := by
  intro y z B C j r u L M N X Y F' G' e dim forms inv proof
  have k : Γ ⊢[PRAAx] SpreadNeighborLattice.isometry A.base.forms (inst1 A.params.forms z) M
      (pairT r z) (pairT u z) X Y := slot_isometry ht g h
  ipra_rw [e] at k using [SpreadNeighborLattice.subst_isometry]
  have v := SpreadNeighborSplitForm.redirect dim forms k inv proof
  exact .andI v.andE₁ (compact_preserves B (i := i) (x := x) (j := j) (t := owner d) v.andE₂)

#print axioms slot_transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
