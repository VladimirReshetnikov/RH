import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealTransfer

/-! # Pulling a row of a subideal back to its source block

The relative index is positive, so the preimage of an accepted
member still lies below the same cutoff. Locating its principal
class in the source block preserves its relative size. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn latticeMem)

variable {Γ : List (Fm PTm 1)} {E e d D A B C v j : PTm 1}

def pullRow {n : ℕ} (E e d D A B C v j : PTm n) :=
  locate E e d D B v (receiveMember E e d D A B (blockValue e d D C v j))

ipra_subst pullRow [subst_locate,subst_receiveMember,subst_blockValue]

theorem pull_row (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (c : Γ ⊢[PRAAx] fullIdeal E C d) (inc : Γ ⊢[PRAAx] columnsIn C A d d)
    (hj : Γ ⊢[PRAAx] occupied E e d D C v j)
    (mz : Γ ⊢[PRAAx] latticeMem A d (blockValue e d D C v j)) :
    let i := pullRow E e d D A B C v j
    let Z := blockValue e d D C v j
    Γ ⊢[PRAAx] occupied E e d D B v i ⋏
      samePrincipal E d (receiveMember E e d D A B Z) (blockValue e d D B v i) ⋏
      (blockSize E e d D C v j ≐ relativeIndex C A d * blockSize E e d D B v i) := by
  ipra_rcases block_spec ord c hj as ⟨iz,_,lz,_,upper⟩
  ipra_rcases subideal_preimage ord a b hit c inc iz mz lz as ⟨iy,my,ly,size,_⟩
  have step := le_congr (one_mul _) size.eqSymm (mul_le_mul_right _ (subideal_index a c inc).andE₁)
  ipra_rcases block_find ord b iy my ly (le_trans step upper) as ⟨hi,same,eq⟩
  exact ipra_and [hi,same,size.eqTrans (congrMul (.eqRefl _) eq.eqSymm)]

#print axioms subst_pullRow
#print axioms pull_row

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
