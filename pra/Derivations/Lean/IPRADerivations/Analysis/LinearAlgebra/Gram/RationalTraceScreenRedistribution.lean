import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenAdapted
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenTotal

/-! # Recover the original output using a change of weights

Only the discarded part is redistributed. Equality of column totals
allows the new rows to use their own stabilizing motions, even when
the original rows admit no sign-reversing permutation. -/

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalCoupled (traceSimilarity)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixAlgebra (matEq)
open RationalMatrixFamilies
open TraceDiagram (orderAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X F A R rep : PTm 2} {T U : PTm 3}
variable {M B m g t f y L N E a C i P D q b r K J x z : PTm n}

theorem discarded_redistributed (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y L N E a C)
    (hi : Γ ⊢[PRAAx] lt i M)
    (rows : Γ ⊢[PRAAx] agrees (discarded X F) (rowTotals T) B
      (pairT i (source N m g t f E C y)) (totalsData J m x) m)
    (balance : Γ ⊢[PRAAx] agrees (columnTotals T) (columnTotals U) J
      (totalsData B m x) (totalsData K m z) m)
    (actions : Γ ⊢[PRAAx] adaptedRows X F A rep U i B m g t f y N E a C K J z) :
    Γ ⊢[PRAAx] matEq (matSum (discarded X F) B (pairT i (source N m g t f E C y)) m)
      (zeroMat m m) m m :=
  cancel_redistributed rows balance (null_of_adapted ord sim hn data hi actions)

theorem raw_total_of_adapted (c : Cut 2) (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y L N E a C)
    (hi : Γ ⊢[PRAAx] lt i M)
    (rows : Γ ⊢[PRAAx] agrees (discarded X F) (rowTotals T) B
      (pairT i (source N m g t f E C y)) (totalsData J m x) m)
    (balance : Γ ⊢[PRAAx] agrees (columnTotals T) (columnTotals U) J
      (totalsData B m x) (totalsData K m z) m)
    (actions : Γ ⊢[PRAAx] adaptedRows X F A rep U i B m g t f y N E a C K J z) :
    let u := source N m g t f E C y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] inst2 (pieceSum pieces) i (sumData m (succ B) (groupData B m (pairT B u) u)) ≐
      matSum F B (pairT i u) m :=
  raw_total c A hi (discarded_redistributed ord sim hn data hi rows balance actions)

#print axioms discarded_redistributed
#print axioms raw_total_of_adapted

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
