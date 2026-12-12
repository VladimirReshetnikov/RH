import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTurn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTurnsList
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborSlotTransfer

/-! A turn of the compact representative preserves every split
trace form. Only the layout already used to redirect the raw split
is needed. In particular this step requires no additional check
against the forms for each automorphism of that representative. -/

set_option autoImplicit false
set_option maxHeartbeats 260000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program

open_ipra
open LeanProofs.IPRA.Analysis.GaussianRationalRightMapRank (rightMap)
open SpreadNeighborLattice (inverse preserves subst_preserves)
open SpreadNeighborSplitForm (layout)
open SpreadNeighborPadding (pad supported)
open SpreadNeighborTurn (equations follow self_layout turn)
open SpreadMatrixTrace (same subst_same)
open SpreadNeighborTraceForm (subst_pull)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A : Program} {x i j r s t u w L M N F G V E : PTm n}

theorem compact_symmetry (A : Program)
    (h : Γ ⊢[PRAAx] preserves A.base.forms L N
      (pairT one (pairT (A.reprAt j (pairT i x)) (pairT (succ i) x)))
      (pairT one (pairT (A.reprAt j (pairT i x)) (pairT (succ i) x))) F) :
    Γ ⊢[PRAAx] preserves A.forms L N (pairT one (pairT j (pairT (succ i) x)))
      (pairT one (pairT j (pairT (succ i) x))) F := by
  ipra_enter [hi] using [subst_same,subst_pull]
  ipra_rw [split_at,previous_at] using [subst_same,subst_pull,subst_reprAt]
  simpa only [Syn.shift,subst_pairT,subst_reprAt,PTm.subst_succ,PTm.subst_zero,one]
    using h.allOpen.wk.impE hi

theorem turn_preserves (hr : Γ ⊢[PRAAx] lt r (inst2 A.compact.orders j (pairT i x)))
    (e : Γ ⊢[PRAAx] inst1 A.params.forms (pairT i x) ≐ L)
    (dim : Γ ⊢[PRAAx] le (inst1 A.base.size (pairT i x)) N)
    (g : Γ ⊢[PRAAx] layout A.base.forms L (inst1 A.base.size (pairT i x)) N
      u (pairT (A.reprAt j (pairT i x)) (pairT i x))
      w (pairT (A.reprAt j (pairT i x)) (pairT (succ i) x)) s) :
    let y := pairT one (pairT j (pairT (succ i) x))
    Γ ⊢[PRAAx] preserves A.forms L N y y
      (pad (A.compact.turnMatrix j r (pairT i x)) (inst1 A.base.size (pairT i x)) N) := by
  have h := original_isometry (A := A) (turn_info (A := A.compact) hr).andE₂
  have q := h.andE₂.andE₂.andE₂
  have e' : Γ ⊢[PRAAx] inst1 A.compact.params.forms (pairT i x) ≐ L := e
  ipra_rw [e'] at q using [subst_preserves]
  exact compact_symmetry A (SpreadNeighborSplitForm.extend dim (self_layout g) q)

theorem turn_chart (hr : Γ ⊢[PRAAx] lt r (inst2 A.compact.orders j (pairT i x)))
    (e : Γ ⊢[PRAAx] inst1 A.params.forms (pairT i x) ≐ L)
    (dim : Γ ⊢[PRAAx] le (inst1 A.base.size (pairT i x)) N)
    (g : Γ ⊢[PRAAx] layout A.base.forms L (inst1 A.base.size (pairT i x)) N
      u (pairT (A.reprAt j (pairT i x)) (pairT i x))
      w (pairT (A.reprAt j (pairT i x)) (pairT (succ i) x)) s)
    (k : Γ ⊢[PRAAx] inverse F G N)
    (p : Γ ⊢[PRAAx] preserves A.forms L N t (pairT one (pairT j (pairT (succ i) x))) F)
    (m : Γ ⊢[PRAAx] supported E (inst1 A.base.size (pairT i x)))
    (a : Γ ⊢[PRAAx] same (rightMap F V N N one) E N one) :
    let z := pairT i x
    let M := inst1 A.base.size z
    let R := pad (A.compact.turnMatrix j r z) M N
    let S := pad (A.compact.turnInverse j r z) M N
    let F' := rightMap R F N N N
    Γ ⊢[PRAAx] equations F' (rightMap G S N N N) V E G R N ⋏
      preserves A.forms L N t (pairT one (pairT j (pairT (succ i) x))) F' := by
  have b := turn_info (A := A.compact) hr
  exact .andI (turn dim b.andE₁ b.andE₂.andE₂.andE₂.andE₁ k m a)
    (follow p (turn_preserves hr e dim g))

#print axioms turn_chart

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborRankWeights.Program
