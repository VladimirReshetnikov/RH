import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenKey
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalScreenTotal

/-! # Recover the unscreened sum at an output

The computed action labels cover the list. For this total we can
cancel before grouping, so a sign change need not fix the action key.
Individual labelled pieces are not identified by this calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadMassFibers (covers subst_covers)
open RationalBlockTriangular (zeroMat)
open RationalMatrixFamilies
open RationalMatrixAlgebra (matEq)
open RationalGreedySubspaceSelection (matSum)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X F p q : PTm 2} {i M B a m g t f y w : PTm n}

theorem raw_total (c : Cut 2) (A : PTm 2) (hi : Γ ⊢[PRAAx] lt i M)
    (cancel : Γ ⊢[PRAAx] matEq
      (matSum (discarded X F) B (pairT i (input a m g t f y)) m) (zeroMat m m) m m) :
    let u := input a m g t f y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] inst2 (pieceSum pieces) i (sumData m (succ B) (groupData B m (pairT B u) u)) ≐
      matSum F B (pairT i u) m := by
  intro u pieces
  have cover : Γ ⊢[PRAAx] covers (labels c X A) B (succ B) (pairT i (pairT B u)) := by
    have bound := label_bound (Γ := Γ) c X A M B u
    unfold allLabels at bound
    ipra_elim bound at i with [hi] using [subst_covers,subst_pairT]
  have size : Γ ⊢[PRAAx] widths width B (pairT i u) m := by
    unfold widths u
    ipra_enter [_hk] using [subst_inst2,subst_pairT,subst_input]
    exact width_at _ _ _ _ _ _ _ _
  exact total_of_cancellation cover size cancel

theorem raw_total_of_reversal (c : Cut 2) (A : PTm 2) (hi : Γ ⊢[PRAAx] lt i M)
    (flip : Γ ⊢[PRAAx] reverses (discarded X F) p q B (pairT i (input a m g t f y)) m w) :
    let u := input a m g t f y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] inst2 (pieceSum pieces) i (sumData m (succ B) (groupData B m (pairT B u) u)) ≐
      matSum F B (pairT i u) m :=
  raw_total c A hi (sum_zero_of_reversal flip)

#print axioms raw_total
#print axioms raw_total_of_reversal

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
