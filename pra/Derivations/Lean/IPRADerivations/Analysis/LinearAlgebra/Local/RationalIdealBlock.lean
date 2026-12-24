import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealRows

/-! # The finite row block of one full ideal

Fix the radius from the uniform balance bound. A row is occupied
when it lies in range and the corresponding summand of the rescaled
count is one. Locate any eligible member by its principal ideal. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalGaugeMinimum (balanceBound)
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalOrthogonalBasis (vecZero)

variable {Γ : List (Fm PTm 1)} {E e d D A v i j X : PTm 1}

def blockValue {n : ℕ} (e d D A v i : PTm n) := rowValue d (balanceBound d D e) v A i

ipra_subst blockValue [subst_rowValue,RationalGaugeMinimum.subst_balanceBound]

def blockSize {n : ℕ} (E e d D A v i : PTm n) := relativeSize E A d (blockValue e d D A v i)

ipra_subst blockSize [subst_relativeSize,subst_blockValue]

def occupied (E e d D A v i : PTm 1) :=
  let C := balanceBound d D e
  lt i (rowLimit d C v A) ⋏ (inst2 (memberRows E e d D C v A) i (var 0) ≐ one)

def locate {n : ℕ} (E e d D A v X : PTm n) :=
  memberIndex E e d D A (rowRadius d (balanceBound d D e) v) X

ipra_subst locate [subst_memberIndex,subst_rowRadius,RationalGaugeMinimum.subst_balanceBound]

theorem block_spec (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (h : Γ ⊢[PRAAx] occupied E e d D A v i) :
    let X := blockValue e d D A v i
    let s := blockSize E e d D A v i
    Γ ⊢[PRAAx] integerRect X d one ⋏ latticeMem A d X ⋏ neg (vecZero X d) ⋏ le one s ⋏ le s v := by
  ipra_rcases row_spec ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ h.andE₂ as ⟨ix,mx,_,_,lx⟩
  exact .andI ix (.andI mx (.andI lx (ideal_row_size ord a h.andE₂)))

theorem block_find (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (mx : Γ ⊢[PRAAx] latticeMem A d X) (lx : Γ ⊢[PRAAx] neg (vecZero X d))
    (small : Γ ⊢[PRAAx] le (relativeSize E A d X) v) :
    let i := locate E e d D A v X
    Γ ⊢[PRAAx] occupied E e d D A v i ⋏ samePrincipal E d X (blockValue e d D A v i) ⋏
      (blockSize E e d D A v i ≐ relativeSize E A d X) := by
  have h := ideal_row_index ord a ix mx lx small
  exact .andI (.andI h.andE₁ h.andE₂.andE₁) h.andE₂.andE₂

theorem block_unique (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (hi : Γ ⊢[PRAAx] occupied E e d D A v i) (hj : Γ ⊢[PRAAx] occupied E e d D A v j)
    (same : Γ ⊢[PRAAx] samePrincipal E d (blockValue e d D A v i) (blockValue e d D A v j)) :
    Γ ⊢[PRAAx] i ≐ j := by
  unfold orderData at ord
  ipra_rcases ord as ⟨field,base,ie,cap,hd⟩
  exact row_unique field base ie cap hd a.andE₂.andE₁ hi.andE₁ hj.andE₁ hi.andE₂ hj.andE₂ same

#print axioms subst_blockValue
#print axioms subst_blockSize
#print axioms subst_locate
#print axioms block_spec
#print axioms block_find
#print axioms block_unique

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
