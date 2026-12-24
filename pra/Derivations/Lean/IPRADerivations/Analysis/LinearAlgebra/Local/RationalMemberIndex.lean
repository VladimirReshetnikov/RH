import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMemberPoint
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrincipalTransfer
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRelativeOrbit

/-! # One word per principal ideal in the restricted grid

The relative index first chooses a centered word. Changing its radix
puts it in the exact enumeration used by the zero coset sum. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockAlgebraDeterminant (isRatField)
open RationalDeterminantFamily (boundedEntries)
open RationalIntegralBlocks (integerBasis integerRect)
open RationalOrthogonalBasis (vecZero)
open RationalCosetCode (latticeMem_congr)
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (matEq matMul matEq_symm)
open RationalStarAlgebraTraceForm (regRep)
open RationalColumnSearch (read_integer radix radix_dilation widen widen_lt)
open RationalGaugeMinimum (balanceBound)

variable {Γ : List (Fm PTm 1)} {E e d D C X A R v H S j k : PTm 1}

def memberIndex {n : ℕ} (E e d D A H X : PTm n) :=
  let c := weight A d
  widen d (c*H) (radix H*c) (orbitIndex E e d D (c*H) X)

ipra_subst memberIndex [RationalIntegralAdjugate.subst_weight,
  RationalColumnSearch.subst_widen,RationalColumnSearch.subst_radix,subst_orbitIndex]

theorem member_index_spec (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (nz : Γ ⊢[PRAAx] le one (weight A d))
    (ix : Γ ⊢[PRAAx] integerRect X d one) (live : Γ ⊢[PRAAx] neg (vecZero X d))
    (ir : Γ ⊢[PRAAx] integerRect R d d)
    (factor : Γ ⊢[PRAAx] matEq (matMul A R d d d) (regRep E d X) d d)
    (h : Γ ⊢[PRAAx] le (relativeSize E A d X) v)
    (fit : Γ ⊢[PRAAx] le (weight A d * v) (pw S d))
    (wide : Γ ⊢[PRAAx] le (balanceBound d D e * S) (weight A d * H)) :
    let c := weight A d
    let j := memberIndex E e d D A H X
    let Y := memberPoint d c H j
    Γ ⊢[PRAAx] lt j (pw (radix H*c) d) ⋏
      (inst2 (memberGrid E e d D (balanceBound d D e) (c*v) A H) j (var 0) ≐ one) ⋏
      samePrincipal E d X Y ⋏ (relativeSize E A d Y ≐ relativeSize E A d X) := by
  let c := weight A d
  let k := orbitIndex E e d D (c*H) X
  let j := memberIndex E e d D A H X
  ipra_rcases relative_index_spec field base ie cap hd ia nz ix live ir factor h fit wide as
    ⟨_,on,mem,same,size⟩
  have iy := read_integer (Γ := Γ) d (c*H) k
  have iz := memberPoint_integer (Γ := Γ) d c H j
  have eq := memberPoint_widen d H k nz
  have alg := field.andE₁.andE₁
  refine .andI (widen_lt d k (radix_dilation H nz)) (.andI ?_ (.andI ?_ ?_))
  · refine (memberGrid_iff _ _ _ _ _ _ _ _ _).iffMpr (.andI ?_
      (latticeMem_congr ia nz hd iy iz (matEq_symm eq) mem))
    exact (orbitBit_congr _ _ _ alg base ie iz iy eq).eqTrans on
  · exact samePrincipal_transport base ix (norm_nonzero field live) iy iz hd same (matEq_symm eq)
  · exact (congrAp2 quoF (norm_congr E eq) (.eqRefl c)).eqTrans size

theorem member_index_unique (field : Γ ⊢[PRAAx] isRatField E e d)
    (base : Γ ⊢[PRAAx] integerBasis E d) (ie : Γ ⊢[PRAAx] integerRect e d one)
    (cap : Γ ⊢[PRAAx] boundedEntries E d d D) (hd : Γ ⊢[PRAAx] le one d)
    (nz : Γ ⊢[PRAAx] le one (weight A d))
    (hj : Γ ⊢[PRAAx] lt j (pw (radix H * weight A d) d))
    (hk : Γ ⊢[PRAAx] lt k (pw (radix H * weight A d) d))
    (left : Γ ⊢[PRAAx] inst2 (memberGrid E e d D C v A H) j (var 0) ≐ one)
    (right : Γ ⊢[PRAAx] inst2 (memberGrid E e d D C v A H) k (var 0) ≐ one)
    (same : Γ ⊢[PRAAx] samePrincipal E d (memberPoint d (weight A d) H j)
      (memberPoint d (weight A d) H k)) :
    Γ ⊢[PRAAx] j ≐ k := by
  have l := (memberGrid_iff E e d D C v A H j).iffMp left
  have r := (memberGrid_iff E e d D C v A H k).iffMp right
  exact memberPoint_injective nz hj hk (selected_principal_unique field base ie cap hd
    (memberPoint_integer _ _ _ _) (memberPoint_integer _ _ _ _) l.andE₁ r.andE₁ same)

#print axioms subst_memberIndex
#print axioms member_index_spec
#print axioms member_index_unique

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
