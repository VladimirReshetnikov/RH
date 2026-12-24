import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalChain
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealRowImage
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSubidealRowPreimage

/-! # A bijection of rows for a subideal of finite index

The forward domain consists of occupied rows whose multiplied size
meets the cutoff. The reverse domain consists of occupied rows whose
selected column lies in the subideal. Uniqueness of the row for a
principal ideal gives the two numerical inverse identities. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn latticeMem)

variable {Γ : List (Fm PTm 1)} {E e d D A B C v i j : PTm 1}

theorem pull_push (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (c : Γ ⊢[PRAAx] fullIdeal E C d) (inc : Γ ⊢[PRAAx] columnsIn C A d d)
    (hi : Γ ⊢[PRAAx] occupied E e d D B v i)
    (small : Γ ⊢[PRAAx] le (relativeIndex C A d * blockSize E e d D B v i) v) :
    let j := pushRow E e d D A B C v i
    Γ ⊢[PRAAx] pullRow E e d D A B C v j ≐ i := by
  ipra_rcases push_row ord a b hit c inc hi small as ⟨hj,mz,f,_⟩
  ipra_rcases pull_row ord a b hit c inc hj mz as ⟨hk,g,_⟩
  ipra_rcases block_spec ord b hi as ⟨iy,my,ly,_,_⟩
  ipra_rcases block_spec ord c hj as ⟨iz,_,lz,_,_⟩
  ipra_rcases block_spec ord b hk as ⟨iw,_,lw,_,_⟩
  ipra_rcases receive_member ord a b hit iz mz lz as ⟨ir,_,lr,_,_⟩
  have eq := (member_compare ord a b hit iy my ly iz mz lz).iffMp f
  exact (block_unique ord b hi hk (samePrincipal_trans ord iy ly ir lr iw lw eq g)).eqSymm

theorem push_pull (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (c : Γ ⊢[PRAAx] fullIdeal E C d) (inc : Γ ⊢[PRAAx] columnsIn C A d d)
    (hj : Γ ⊢[PRAAx] occupied E e d D C v j)
    (mz : Γ ⊢[PRAAx] latticeMem A d (blockValue e d D C v j)) :
    let i := pullRow E e d D A B C v j
    Γ ⊢[PRAAx] le (relativeIndex C A d * blockSize E e d D B v i) v ⋏
      (pushRow E e d D A B C v i ≐ j) := by
  ipra_rcases pull_row ord a b hit c inc hj mz as ⟨hi,g,size⟩
  ipra_rcases block_spec ord c hj as ⟨iz,_,lz,_,upper⟩
  have small := le_congr size (.eqRefl _) upper
  ipra_rcases push_row ord a b hit c inc hi small as ⟨hk,_,f,_⟩
  ipra_rcases block_spec ord b hi as ⟨iy,my,ly,_,_⟩
  ipra_rcases block_spec ord c hk as ⟨iw,_,lw,_,_⟩
  ipra_rcases send_member ord a b hit iy my ly as ⟨it,_,live,_,_⟩
  have eq := (member_compare ord a b hit iy my ly iz mz lz).iffMpr (samePrincipal_symm g)
  exact .andI small (block_unique ord c hk hj
    (samePrincipal_trans ord iw lw it live iz lz (samePrincipal_symm f) eq))

#print axioms pull_push
#print axioms push_pull

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
