import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceScreenRedistribution
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixWeightBalance

/-! # Change the weights of trace contributions using scalar identities

The columns are the common samples. Their weights may vary with the
sample. A partition of unity also lets the discarded terms themselves
serve as columns, without a separate representation of the original rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 46000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen

open_ipra
open RationalCoupled (traceSimilarity)
open RationalGreedySubspaceSelection (matSum)
open RationalMatrixFamilies
open TraceDiagram (orderAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {X F A R rep G W V : PTm 2}
variable {M B m g t f y L N E a C i P D q b r K J x w z : PTm n}

theorem raw_total_of_weights (c : Cut 2) (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y L N E a C)
    (hi : Γ ⊢[PRAAx] lt i M)
    (rows : Γ ⊢[PRAAx] agrees (discarded X F) (rowTotals (distributed W G)) B
      (pairT i (source N m g t f E C y)) (totalsData J m (weightsData m w x)) m)
    (balance : Γ ⊢[PRAAx] weightBalance W V B K J w z)
    (actions : Γ ⊢[PRAAx] adaptedRows X F A rep (distributed V G)
      i B m g t f y N E a C K J (weightsData m z x)) :
    let u := source N m g t f E C y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] inst2 (pieceSum pieces) i (sumData m (succ B) (groupData B m (pairT B u) u)) ≐
      matSum F B (pairT i u) m :=
  raw_total_of_adapted c ord sim hn data hi rows (columns_of_balance G m x balance) actions

theorem raw_total_of_unity (c : Cut 2) (ord : Γ ⊢[PRAAx] orderAt E a C f D q b r)
    (sim : Γ ⊢[PRAAx] traceSimilarity E a C P N (two*f))
    (hn : Γ ⊢[PRAAx] le one N)
    (data : Γ ⊢[PRAAx] terms X F A R M B m g t f y L N E a C)
    (hi : Γ ⊢[PRAAx] lt i M)
    (unit : Γ ⊢[PRAAx] unitWeights V K B z)
    (actions : Γ ⊢[PRAAx] adaptedRows X F A rep (distributed V (discarded X F))
      i B m g t f y N E a C K B (weightsData m z (pairT i (source N m g t f E C y)))) :
    let u := source N m g t f E C y
    let pieces := byOutput (labels c X A) (screened X F)
    Γ ⊢[PRAAx] inst2 (pieceSum pieces) i (sumData m (succ B) (groupData B m (pairT B u) u)) ≐
      matSum F B (pairT i u) m :=
  raw_total c A hi (cancel_by_rows (columns_of_unity (discarded X F) m _ unit)
    (null_of_adapted ord sim hn data hi actions))

#print axioms raw_total_of_weights
#print axioms raw_total_of_unity

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceScreen
