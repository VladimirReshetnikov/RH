import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenPhaseAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenTotal
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixWeightBalance

/-! # Recover a trace total by balancing scalar weights

Use a common list of phase samples for the original and adapted
motions. Only the sums of weights at each sample must agree on the
discarded part. The two lists of motions can have different sizes. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen.PhaseFamily

open_ipra
open RationalBlockTriangular (subst_zeroMat)
open RationalCoupled (traceSimilarity subst_traceSimilarity)
open RationalGreedySubspaceSelection (matSum subst_matSum)
open RationalMatrixAlgebra (subst_matEq)
open RationalMatrixFamilies
open RationalNegacyclic (data subst_data)
open TraceDiagram (orderAt subst_orderAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {S : PhaseFamily} {X F A : PTm 2} {i M B K J b d m g t f y N E a C P D q l r : PTm n}

def actions (S : PhaseFamily) (A i K J b d m g t f y N E a C : PTm n) :=
  let w := pairT i (source N m g t f E C y)
  Fm.all (lt (var 0) (Syn.shift K) ⟶
    S.responds (inst2 S.motion (var 0) (Syn.shift w)) (Syn.shift A) (Syn.shift g) (Syn.shift t)
      (Syn.shift f) (Syn.shift N) (Syn.shift E) (Syn.shift a) (Syn.shift C)
      (var 0) (Syn.shift J) (Syn.shift b) (Syn.shift d) (Syn.shift m) (Syn.shift w))

theorem cancel_rows {H : PTm n} (ord : Γ ⊢[PRAAx] orderAt E a C f D q l r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (cert : Γ ⊢[PRAAx] S.actions H i K J b d m g t f y N E a C) :
    let w := pairT i (source N m g t f E C y)
    Γ ⊢[PRAAx] nullRows (distributed S.omitted S.samples) K J m (weightsData m w (data b d m w)) := by
  intro w
  have rows := cert.allOpen
  unfold nullRows w
  ipra_enter [hk] with [ord,sim,hn] using [subst_orderAt,subst_traceSimilarity,subst_matEq,
    subst_matSum,subst_weightsData,subst_data,subst_zeroMat,subst_source]
  have law := rows.wk.impE hk
  simp only [Syn.shift,subst_pairT,subst_source] at law
  exact row_zero (S := S) ord sim hn law

def atOutput (S : PhaseFamily) (X F A : PTm 2) (i B K J b d m g t f y N E a C : PTm n) :=
  let u := source N m g t f E C y
  let w := pairT i u
  agrees F (rowTotals (distributed S.original S.samples)) B w
      (totalsData J m (weightsData m w (data b d m w))) m ⋏
    weightBalance (omitWeights (check X) blocks S.original) S.omitted B K J w w ⋏
    S.actions (inst2 A i u) i K J b d m g t f y N E a C

theorem total (c : Cut 2) (ord : Γ ⊢[PRAAx] orderAt E a C f D q l r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N) (hi : Γ ⊢[PRAAx] lt i M)
    (cert : Γ ⊢[PRAAx] S.atOutput X F A i B K J b d m g t f y N E a C) :
    let u := source N m g t f E C y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] inst2 (pieceSum pieces) i (sumData m (succ B) (groupData B m (pairT B u) u)) ≐
      matSum F B (pairT i u) m := by
  intro u pieces
  have size : Γ ⊢[PRAAx] widths width B (pairT i u) m := by
    unfold widths u
    ipra_enter [_hk] using [subst_inst2,subst_pairT,subst_source]
    exact width_at _ _ _ _ _ _ _ _
  have rows := omitted_rows (check X) blocks size cert.andE₁
  have balance := columns_of_balance S.samples m (data b d m (pairT i u)) cert.andE₂.andE₁
  exact raw_total c A hi (cancel_redistributed rows balance (cancel_rows ord sim hn cert.andE₂.andE₂))

#print axioms cancel_rows
#print axioms total

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen.PhaseFamily
