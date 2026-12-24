import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealBlock
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealMembership

/-! # The forward row of a subideal inclusion

Transport the selected column, then find the row of its principal
ideal in the larger lattice. The selection step preserves subideal
membership and the increase in size is exactly the relative index. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn latticeMem)

variable {Γ : List (Fm PTm 1)} {E e d D A B C v i : PTm 1}

def pushRow {n : ℕ} (E e d D A B C v i : PTm n) :=
  locate E e d D C v (sendMember E e d D A B (blockValue e d D B v i))

ipra_subst pushRow [subst_locate,subst_sendMember,subst_blockValue]

theorem push_row (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (c : Γ ⊢[PRAAx] fullIdeal E C d) (inc : Γ ⊢[PRAAx] columnsIn C A d d)
    (hi : Γ ⊢[PRAAx] occupied E e d D B v i)
    (small : Γ ⊢[PRAAx] le (relativeIndex C A d * blockSize E e d D B v i) v) :
    let j := pushRow E e d D A B C v i
    let Y := blockValue e d D B v i
    let Z := blockValue e d D C v j
    Γ ⊢[PRAAx] occupied E e d D C v j ⋏ latticeMem A d Z ⋏
      samePrincipal E d (sendMember E e d D A B Y) Z ⋏
      (blockSize E e d D C v j ≐ relativeIndex C A d * blockSize E e d D B v i) := by
  ipra_rcases block_spec ord b hi as ⟨iy,my,ly,_,_⟩
  ipra_rcases subideal_image ord a b hit c inc iy my ly as ⟨it,ma,mc,lt,size⟩
  have bound := le_congr size.eqSymm (.eqRefl _) small
  ipra_rcases block_find ord c it mc lt bound as ⟨hj,same,eq⟩
  ipra_rcases block_spec ord c hj as ⟨iz,_,lz,_,_⟩
  have mz := (ideal_mem_iff ord a it lt iz lz same).iffMp ma
  exact ipra_and [hj,mz,same,eq.eqTrans size]

#print axioms subst_pushRow
#print axioms push_row

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
