import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsNodes
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailRows

/-! Pay the integer range for just the tail. The panel at the upper
endpoint is excluded, so no estimate at the next integer is needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailRange

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit_positive)
open NearRowsNodes (cutoffRange cutoff_range_at subst_cutoffRange)
open PrimeRemainderDyadicCutoffBound (right_cutoff_bounds)
open PrimeRemainderDyadicLaplaceQuadrature (Grid integerCutoff nodeNum nodeDen nearAt)
open PrimeRemainderMellinDirichletPrefix (panels mesh_ends_at_cutoff)
open RHContourMellinWindow (subst_nodeDen)
open RHContourRowBound (before)
open RHContourTailRows (near)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)} (g : Grid)

theorem at_panel (i x A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (cut : Γ ⊢[PRAAx] scalarAt g.source.cutoff x ≐ B)
    (lo : Γ ⊢[PRAAx] le (panels g A x) i) (hi : Γ ⊢[PRAAx] lt i (panels g B x))
    (est : Γ ⊢[PRAAx] cutoffRange g A B x) :
    Γ ⊢[PRAAx] nearAt g i x := by
  let b := nodeDen g x
  let k := integerCutoff g i x
  have pos : Γ ⊢[PRAAx] le one b := unit_positive _
  have low : Γ ⊢[PRAAx] le (A*b) (nodeNum g i x) := by
    unfold nodeNum
    ipra_le! with [lo,mesh_ends_at_cutoff g A x ha] using [b]
  have left : Γ ⊢[PRAAx] le A k := Common.mul_cancel_le pos
    (le_congr (mul_comm _ _) (mul_comm _ _)
      (le_trans low (right_cutoff_bounds _ _ pos).andE₂.andE₁))
  have right : Γ ⊢[PRAAx] le k B :=
    Division.quo_lt_of_lt_mul (Common.pos_of_one_le pos)
      (le_congr (.eqRefl _) (mul_comm _ _) (before g i B x hb off hi))
  exact .andI (le_congr (.eqRefl _) cut.eqSymm right) (cutoff_range_at g A B x k est left right)

theorem transfer (N x A B : PTm n)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (off : Γ ⊢[PRAAx] scalarAt g.offset x ≐ zero)
    (cut : Γ ⊢[PRAAx] scalarAt g.source.cutoff x ≐ B)
    (hn : Γ ⊢[PRAAx] le N (panels g B x)) (est : Γ ⊢[PRAAx] cutoffRange g A B x) :
    Γ ⊢[PRAAx] near g (panels g A x) N x := by
  unfold near
  ipra_enter [hi,lo] with [ha,hb,off,cut,hn,est] using
    [panels,subst_nodeDen,subst_scalarAt,subst_cutoffRange]
  exact at_panel g (var 0) _ _ _ ha hb off cut lo (le_trans hi hn) est

#print axioms at_panel
#print axioms transfer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTailRange
